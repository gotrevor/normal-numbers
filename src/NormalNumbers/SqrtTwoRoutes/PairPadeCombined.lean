/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairPadeNorm

/-!
# Combining two Padé forms: the integer core of the `25N/11` pair window

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

One Padé form at a time stops at `16/7` (`PairPadeNorm`).  The
`[2/1]` and `[3/1]` forms `z = value21`, `w = value31` combine into
`E = z^6 − 2(3456 j³ T³ w)²`.

* `E ≠ 0`, because `√2` is irrational (`combined_ne_zero`).
* `2^min(24h, 10t) ∣ E`, from the two one-form divisibilities (`dyadic_precision`).
* The leading terms cancel: `z ≈ 4jBX` and `B² ≈ 18T²`, so `z^6 ≈ 2(3456 j³ T³ X³)²`.  Hence
  `|E| ≤ 10^30 (T^5 X^7 + T^7 X^4 + T^8 X^2)` for `1 ≤ X ≤ T` (`archimedean`).

The log-linear split (`combine11`) and the assembly (`scale_ratio_eleven`, `end_scale_twentyfive`)
are new here.  The exponent result: `11(h − k) ≤ 3q + O(1)`, so `2^(11v) ≲ Q^25`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairPadeCombined

open PairPadeNorm

/-! ### The combined form -/

def combinedValue (z w j T : ℤ) : ℤ := z^6-2*(3456*j^3*T^3*w)^2

theorem combined_ne_zero (z w j T : ℤ) (hw : w≠0) (hj : j≠0) (ht : T≠0) :
    combinedValue z w j T ≠ 0 := by
  let b := 3456*j^3*T^3*w
  have hb : b≠0 := by dsimp [b]; positivity
  intro he
  have h : (z:ℝ)^6-2*(b:ℝ)^2=0 := by exact_mod_cast he
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hprod : (Real.sqrt 2*(b:ℝ)-(z^3:ℤ))*(Real.sqrt 2*(b:ℝ)-(-z^3:ℤ))=0 := by
    push_cast
    nlinarith only [h,congrArg (fun x : ℝ => x*(b:ℝ)^2) hs]
  rcases mul_eq_zero.mp hprod with h1|h1
  · exact (irrational_sqrt_two.mul_intCast hb).ne_int _ (sub_eq_zero.mp h1)
  · exact (irrational_sqrt_two.mul_intCast hb).ne_int _ (sub_eq_zero.mp h1)

theorem combined_dvd (z w j T G : ℤ) (hz : G∣z^6) (hw : G∣(T^3*w)^2) :
    G∣combinedValue z w j T := by
  unfold combinedValue
  rw [show 2*(3456*j^3*T^3*w)^2 = (T^3*w)^2*(2*(3456*j^3)^2) by ring]
  exact dvd_sub hz (dvd_mul_of_dvd_left hw _)

theorem dyadic_precision (h t : ℕ) (z w j : ℤ)
    (hz : (2:ℤ)^(min (4*h) (2*t)) ∣ z)
    (hw : (2:ℤ)^(min (5*h) (2*t)) ∣ w) :
    (2:ℤ)^(min (24*h) (10*t)) ∣ combinedValue z w j (2^t) := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hw
  apply combined_dvd
  · have he : min (24*h) (10*t) ≤ min (4*h) (2*t)*6 := by omega
    rw [ha,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
  · have he : min (24*h) (10*t) ≤ (t*3+min (5*h) (2*t))*2 := by omega
    rw [hb,←mul_assoc,←pow_mul,←pow_add,mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _

/-! ### The cancellation bound -/

private def major (T X : ℤ) := 10^30*(T^5*X^7 + T^7*X^4 + T^8*X^2)

-- Coefficients after reduction by B²=Y.  The expression is affine in B.
private def evenPart (c l e v u Y : ℤ) :=
  c^6+15*c^4*l^2*Y+15*c^2*l^4*Y^2+l^6*Y^3-2*u^2*(e^2+v^2*Y)
private def oddPart (c l e v u Y : ℤ) :=
  6*c^5*l+20*c^3*l^3*Y+6*c*l^5*Y^2-4*u^2*e*v

private theorem reduce (c l e v u Y B : ℤ) (hy : B^2=Y) :
    (c+l*B)^6-2*(u*(e+v*B))^2 =
    evenPart c l e v u Y+B*oddPart c l e v u Y := by
  subst Y; unfold evenPart oddPart; ring

private def affine (j T X B : ℤ) : ℤ :=
  let c := X^2-8*j^2*X+8*j^4
  let l := 4*j*(X-2*j^2)
  let e := X^3+12*j^2*X^2-72*j^4*X+64*j^6
  let v := 8*j^3*(5*X-8*j^2)
  let u := 3456*j^3*T^3
  let Y := 18*T^2+j^2-X
  evenPart c l e v u Y + B*oddPart c l e v u Y

-- At either endpoint B=0,5T both differences major ± affine have
-- nonnegative coefficients in X-1 and T-X for each switch digit.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem endpoints (j T X : ℤ) (hj : 0≤j) (hj2 : j≤2)
    (hx : 1≤X) (ht : X≤T) :
    |affine j T X 0| ≤ major T X ∧ |affine j T X (5*T)| ≤ major T X := by
  obtain ⟨x,hx',hxv⟩ : ∃ x : ℤ, 0≤x ∧ X=x+1 := ⟨X-1,by omega,by omega⟩
  obtain ⟨t,ht',htv⟩ : ∃ t : ℤ, 0≤t ∧ T=X+t := ⟨T-X,by omega,by omega⟩
  subst T; subst X
  interval_cases j <;> constructor <;> apply abs_le.mpr <;> constructor <;>
    apply sub_nonneg.mp <;> unfold major affine evenPart oddPart <;> dsimp only <;>
    ring_nf <;> positivity

/-- The real-size bound for the combined, nonzero Padé value. -/
theorem archimedean (j T X B z w : ℤ) (hj : 0≤j) (hj2 : j≤2) (hx : 1≤X) (ht : X≤T)
    (hb : 0≤B) (hb5 : B≤5*T) (hy : B^2=18*T^2+j^2-X)
    (hz : z=(X^2-8*j^2*X+8*j^4)+4*j*(X-2*j^2)*B)
    (hw : w=(X^3+12*j^2*X^2-72*j^4*X+64*j^6)+8*j^3*(5*X-8*j^2)*B) :
    |z^6-2*(3456*j^3*T^3*w)^2| ≤ 10^30*(T^5*X^7+T^7*X^4+T^8*X^2) := by
  change _ ≤ major T X
  rw [hz,hw,reduce _ _ _ _ _ _ _ hy]
  change |affine j T X B| ≤ _
  obtain ⟨h0,h5⟩ := endpoints j T X hj hj2 hx ht
  unfold affine at *
  dsimp only at *
  simp only [zero_mul, add_zero, abs_le] at *
  by_cases hs : 0 ≤ oddPart (X^2-8*j^2*X+8*j^4) (4*j*(X-2*j^2))
      (X^3+12*j^2*X^2-72*j^4*X+64*j^6) (8*j^3*(5*X-8*j^2)) (3456*j^3*T^3) (18*T^2+j^2-X)
  · constructor
    · linarith only [h0.1, mul_nonneg hb hs]
    · linarith only [h5.2, mul_le_mul_of_nonneg_right hb5 hs]
  · constructor
    · linarith only [h5.1, mul_le_mul_of_nonpos_right hb5 (le_of_not_ge hs)]
    · linarith only [h0.2, mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hs)]

/-! ### The log-linear case split -/

/-- Log-linear case split (`25/11`): the three Padé forms and the combined form force
`H^11 ≤ (3c)^12 Q³ K^11`.  192 cases, each closed by `linarith`. -/
theorem combine11 (H Q K c : ℝ) (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (hHQ : H ≤ 2 * Q) (hKQ : K ≤ Q)
    (e1 : H ^ 4 ≤ c * (Q * H ^ 2 * K) ∨ 2 * (Q * H) ^ 2 ≤ c * (Q * H ^ 2 * K))
    (e2 : H ^ 5 ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K) ∨
      2 * (Q * H) ^ 2 ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K))
    (e3 : H ^ 5 ≤ c * (Q * H + H ^ 4 * K ^ 4) ∨ 2 * (Q * H) ^ 2 ≤ c * (Q * H + H ^ 4 * K ^ 4))
    (e4 : H ^ 24 ≤ c * ((Q*H)^5*(H*K)^7 + (Q*H)^7*(H*K)^4 + (Q*H)^8*(H*K)^2) ∨
      (Q * H) ^ 10 ≤ c * ((Q*H)^5*(H*K)^7 + (Q*H)^7*(H*K)^4 + (Q*H)^8*(H*K)^2)) :
    H ^ 11 ≤ (3 * c) ^ 12 * Q ^ 3 * K ^ 11 := by
  have hH0 : 0 < H := by linarith
  have hQ0 : 0 < Q := by linarith
  have hK0 : 0 < K := by linarith
  have hc0 : 0 < c := by linarith
  set h := Real.log H with hh
  set q := Real.log Q with hq
  set k := Real.log K with hk
  set l := Real.log (3 * c) with hl
  have lH : 0 ≤ h := Real.log_nonneg hH
  have lQ : 0 ≤ q := Real.log_nonneg hQ
  have lK : 0 ≤ k := Real.log_nonneg hK
  have l3 : Real.log 3 + Real.log c = l := by rw [hl, Real.log_mul (by norm_num) hc0.ne']
  have lc : 0 ≤ Real.log c := Real.log_nonneg hc
  have l2 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have l20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log of a monomial
  have M : ∀ (a b d : ℕ), Real.log (Q ^ a * H ^ b * K ^ d) = a * q + b * h + d * k := by
    intro a b d
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have Lw : ∀ (x : ℝ) (a b d : ℕ), 0 < x → x ≤ 3 * c * (Q ^ a * H ^ b * K ^ d) →
      Real.log x ≤ l + a * q + b * h + d * k := by
    intro x a b d hx h1
    have := Real.log_le_log hx h1
    rw [Real.log_mul (by positivity) (by positivity), M] at this; linarith
  -- a sum of at most three monomials is at most 3c times the largest
  have S3 : ∀ x s t r : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ r → x ≤ c * (s + t + r) →
      x ≤ 3 * c * s ∨ x ≤ 3 * c * t ∨ x ≤ 3 * c * r := by
    intro x s t r hs ht hr h1
    have hm : s + t + r ≤ 3 * max s (max t r) := by
      linarith [le_max_left s (max t r), le_max_right s (max t r), le_max_left t r,
        le_max_right t r]
    have hx : x ≤ 3 * c * max s (max t r) := by
      nlinarith [mul_le_mul_of_nonneg_left hm hc0.le]
    rcases le_total (max t r) s with h2 | h2
    · rw [max_eq_left h2] at hx; exact Or.inl hx
    · rw [max_eq_right h2] at hx
      rcases le_total r t with h3 | h3
      · rw [max_eq_left h3] at hx; exact Or.inr (Or.inl hx)
      · rw [max_eq_right h3] at hx; exact Or.inr (Or.inr hx)
  have LH : ∀ n : ℕ, Real.log (H ^ n) = n * h := fun n => Real.log_pow H n
  have LT : Real.log (2 * (Q * H) ^ 2) = Real.log 2 + 2 * q + 2 * h := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul hQ0.ne' hH0.ne']
    push_cast; ring
  have LT10 : Real.log ((Q * H) ^ 10) = 10 * q + 10 * h := by
    rw [Real.log_pow, Real.log_mul hQ0.ne' hH0.ne']; push_cast; ring
  -- each hypothesis, in logs
  have f1 : 4 * h ≤ l + q + 2 * h + k ∨ Real.log 2 + 2 * q + 2 * h ≤ l + q + 2 * h + k := by
    have e : Q * H ^ 2 * K = Q ^ 1 * H ^ 2 * K ^ 1 := by ring
    rcases e1 with a | a
    · left; have := Lw (H ^ 4) 1 2 1 (by positivity) (by rw [← e]; nlinarith); rw [LH] at this
      push_cast at this; linarith
    · right; have := Lw (2 * (Q * H) ^ 2) 1 2 1 (by positivity) (by rw [← e]; nlinarith)
      rw [LT] at this
      push_cast at this; linarith
  have f2 : ∀ x : ℝ, 0 < x → x ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K) →
      Real.log x ≤ l + 3 * h + 3 * k ∨ Real.log x ≤ l + q + 2 * h + k := by
    intro x hx a
    rcases S3 x (H ^ 3 * K ^ 3) (Q * H ^ 2 * K) 0 (by positivity) (by positivity) le_rfl
      (by linarith) with b | b | b
    · left; have := Lw x 0 3 3 hx (by simpa using b); push_cast at this; linarith
    · right; have := Lw x 1 2 1 hx (by simpa using b); push_cast at this; linarith
    · nlinarith
  have f3 : ∀ x : ℝ, 0 < x → x ≤ c * (Q * H + H ^ 4 * K ^ 4) →
      Real.log x ≤ l + q + h ∨ Real.log x ≤ l + 4 * h + 4 * k := by
    intro x hx a
    rcases S3 x (Q * H) (H ^ 4 * K ^ 4) 0 (by positivity) (by positivity) le_rfl
      (by linarith) with b | b | b
    · left; have := Lw x 1 1 0 hx (by simpa using b); push_cast at this; linarith
    · right; have := Lw x 0 4 4 hx (by simpa using b); push_cast at this; linarith
    · nlinarith
  have f4 : ∀ x : ℝ, 0 < x →
      x ≤ c * ((Q*H)^5*(H*K)^7 + (Q*H)^7*(H*K)^4 + (Q*H)^8*(H*K)^2) →
      Real.log x ≤ l + 5 * q + 12 * h + 7 * k ∨ Real.log x ≤ l + 7 * q + 11 * h + 4 * k ∨
        Real.log x ≤ l + 8 * q + 10 * h + 2 * k := by
    intro x hx a
    rcases S3 x ((Q*H)^5*(H*K)^7) ((Q*H)^7*(H*K)^4) ((Q*H)^8*(H*K)^2) (by positivity)
      (by positivity) (by positivity) a with b | b | b
    · left; have := Lw x 5 12 7 hx (by nlinarith); push_cast at this; linarith
    · right; left; have := Lw x 7 11 4 hx (by nlinarith); push_cast at this; linarith
    · right; right; have := Lw x 8 10 2 hx (by nlinarith); push_cast at this; linarith
  have hHQl : h ≤ Real.log 2 + q := by
    rw [hh, hq, ← Real.log_mul (by norm_num) hQ0.ne']; exact Real.log_le_log hH0 hHQ
  have hKQl : k ≤ q := Real.log_le_log hK0 hKQ
  have g2 : (5 * h ≤ l + 3 * h + 3 * k ∨ 5 * h ≤ l + q + 2 * h + k) ∨
      (Real.log 2 + 2 * q + 2 * h ≤ l + 3 * h + 3 * k ∨
        Real.log 2 + 2 * q + 2 * h ≤ l + q + 2 * h + k) := by
    rcases e2 with a | a
    · left; have := f2 _ (by positivity) a; rw [LH] at this; push_cast at this; exact this
    · right; have := f2 _ (by positivity) a; rw [LT] at this; exact this
  have g3 : (5 * h ≤ l + q + h ∨ 5 * h ≤ l + 4 * h + 4 * k) ∨
      (Real.log 2 + 2 * q + 2 * h ≤ l + q + h ∨ Real.log 2 + 2 * q + 2 * h ≤ l + 4 * h + 4 * k) := by
    rcases e3 with a | a
    · left; have := f3 _ (by positivity) a; rw [LH] at this; push_cast at this; exact this
    · right; have := f3 _ (by positivity) a; rw [LT] at this; exact this
  have g4 : (24 * h ≤ l + 5 * q + 12 * h + 7 * k ∨ 24 * h ≤ l + 7 * q + 11 * h + 4 * k ∨
        24 * h ≤ l + 8 * q + 10 * h + 2 * k) ∨
      (10 * q + 10 * h ≤ l + 5 * q + 12 * h + 7 * k ∨ 10 * q + 10 * h ≤ l + 7 * q + 11 * h + 4 * k ∨
        10 * q + 10 * h ≤ l + 8 * q + 10 * h + 2 * k) := by
    rcases e4 with a | a
    · left; have := f4 _ (by positivity) a; rw [LH] at this; push_cast at this; exact this
    · right; have := f4 _ (by positivity) a; rw [LT10] at this; exact this
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow]
  push_cast
  rcases f1 with a1 | a1 <;> rcases g2 with (a2 | a2) | (a2 | a2) <;>
    rcases g3 with (a3 | a3) | (a3 | a3) <;>
    first
    | linarith
    | (rcases g4 with (a4 | a4 | a4) | (a4 | a4 | a4) <;> linarith)

/-! ### Assembly -/

set_option exponentiation.threshold 2048

/-- `min(H^N, T²)`-divisibility of a Padé value, from its identity. -/
theorem pow_min_dvd (a t N : ℕ) (Z F G : ℤ) (hz : Z = ((2:ℤ)^a)^N * F + 18*((2:ℤ)^t)^2 * G) :
    (2:ℤ)^(min (N*a) (2*t)) ∣ Z := by
  rw [hz]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _)
  · rw [← pow_mul, mul_comm a N]; exact pow_dvd_pow 2 (min_le_left _ _)
  · rw [← pow_mul, mul_comm t 2]; exact pow_dvd_pow 2 (min_le_right _ _)

/-- **`H^11 ≤ 2^1250 Q³ K^11`** from the `[2/1]`, `[3/1]`, `[4/0]` forms and the combined form. -/
theorem scale_ratio_eleven (u a : ℕ) (A j K : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hKQ : K ≤ 45*(2:ℤ)^u) :
    ((2:ℤ)^a)^11 ≤ 2^1250 * ((2:ℤ)^u)^3 * K^11 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  rw [← hQd] at hD hK hKQ ⊢
  rw [← hHd] at hK ⊢
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  have hK11 : 1 ≤ K^11 := one_le_pow₀ hK1
  have hQ3 : 1 ≤ Q^3 := one_le_pow₀ hQ1
  have h1250 : (1:ℤ) ≤ 2^1250 := one_le_pow₀ (by norm_num)
  have hbig : (1:ℤ) ≤ 2^1250 * Q^3 := by nlinarith only [hQ3, h1250]
  have hHQ : H ≤ 2*Q := by
    rw [hHd, hQd, show (2:ℤ)*2^u = 2^(u+1) by ring]; exact pow_le_pow_right₀ (by norm_num) hau
  -- `j = 0`: `K = 9HD ≥ 9H`
  rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj1
  · subst hj
    have hHK : H ≤ K := by nlinarith only [hK, hD, hH1]
    have := pow_le_pow_left₀ (by omega) hHK 11
    nlinarith only [this, hbig, hK11]
  -- small `H`
  rcases (show H < 288 ∨ 288 ≤ H by omega) with hs | hs
  · have h11 : H^11 ≤ 288^11 := pow_le_pow_left₀ (by omega) hs.le 11
    have : (288:ℤ)^11 ≤ 2^1250 := by norm_num
    nlinarith only [h11, this, hbig, hK11, hQ3]
  -- `K > Q`: `H ≤ 2Q < 2K`
  rcases (show Q < K ∨ K ≤ Q by omega) with hk | hk
  · have hH2K : H ≤ 2*K := by omega
    have := pow_le_pow_left₀ (by omega) hH2K 11
    have e : (2*K)^11 = 2^11*K^11 := by ring
    have : (2:ℤ)^11 ≤ 2^1250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    nlinarith only [this, hbig, hK11, e, ‹H^11 ≤ (2*K)^11›, hQ3]
  -- the main case
  obtain ⟨B, hB⟩ : ∃ B, B = 3*H*A + j := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = H*K := ⟨_, rfl⟩
  have hx : X = 18*(Q*H)^2 + j^2 - B^2 := by rw [hX, hB, hK]; ring
  have hA2 : 2*A < 3*Q := by nlinarith only [hD, hA0, hQ1]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hjB : j ≤ B := by rw [hB]; nlinarith only [hA0, hH1]
  have hQH : 288 ≤ Q*H := by nlinarith only [hQ1, hs]
  have hB5 : B ≤ 5*(Q*H) := by
    have : 2*B < 9*Q*H + 4 := by
      rw [hB]; nlinarith only [mul_lt_mul_of_pos_left hA2 (show 0 < 3*H by omega), hj2]
    nlinarith only [this, hQH]
  have hB7 : B ≤ 7*Q*H := by nlinarith only [hB5, hQH]
  have hX0 : 288 ≤ X := by rw [hX]; nlinarith only [hs, hK1]
  have hXp : 0 < X := by omega
  have hXT : X ≤ Q*H := by rw [hX]; nlinarith only [hk, hH1]
  have hj4 : j^2 ≤ 4 := by nlinarith only [hj1, hj2]
  have hT : Q*H = 2^(u+a) := by rw [hQd, hHd, pow_add]
  have p21 := positive21 B j X hB0 (by omega) hXp (by nlinarith only [hj4, hX0])
  have p31 := positive31 B j X hB0 (by omega) hXp (by nlinarith only [hj4, hX0])
  have l21 := dyadic_lower a (u+a) 4 (value21 B j X) _ _ p21
    (by rw [identity21 A H (Q*H) j B X hB hx, hT, hHd])
  have l31 := dyadic_lower a (u+a) 5 (value31 B j X) _ _ p31
    (by rw [identity31 A H (Q*H) j B X hB hx, hT, hHd])
  have l40 := dyadic_lower a (u+a) 5 (value40 B j X) _ _ (positive40 B j X hjB (by omega) hXp)
    (by rw [identity40 A H (Q*H) j B X hB hx, hT, hHd])
  rw [← hHd, ← hT] at l21 l31 l40
  have u21 : value21 B j X ≤ 2^17*(Q*H^2*K) := (upper21 B j X hB0 (by omega) hj2 hXp
    (by nlinarith only [hj4, hX0])).trans (by rw [hX]; exact size21 Q H K B hQ1 hH1 hK1 hB7 hKQ)
  have u31 : value31 B j X ≤ 2^17*(H^3*K^3 + Q*H^2*K) := (upper31 B j X hB0 (by omega) hj2 hXp).trans
    (by rw [hX]; exact size31 Q H K B hQ1 hH1 hK1 hB7)
  have u40 : value40 B j X ≤ 2^17*(Q*H + H^4*K^4) := (upper40 B j X hB0 (by omega) hj2 hXp).trans
    (by rw [hX]; exact size40 Q H K B hQ1 hH1 hK1 hB7)
  -- the combined form
  have hz := pow_min_dvd a (u+a) 4 (value21 B j X) _ _
    (by rw [identity21 A H (Q*H) j B X hB hx, hT, hHd])
  have hw := pow_min_dvd a (u+a) 5 (value31 B j X) _ _
    (by rw [identity31 A H (Q*H) j B X hB hx, hT, hHd])
  have hE := dyadic_precision a (u+a) (value21 B j X) (value31 B j X) j hz hw
  have hne := combined_ne_zero (value21 B j X) (value31 B j X) j (2^(u+a)) p31.ne' (by omega)
    (by positivity)
  have hlow : (2:ℤ)^(min (24*a) (10*(u+a))) ≤ |combinedValue (value21 B j X) (value31 B j X) j
      (2^(u+a))| := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hE)
  have harch := archimedean j (Q*H) X B (value21 B j X) (value31 B j X) hj0 hj2 (by omega) hXT
    hB0 hB5 (by rw [hx]; ring) (by unfold value21; ring) (by unfold value31; ring)
  rw [hT] at harch
  unfold combinedValue at hlow
  have e4i : H^24 ≤ 10^30*((Q*H)^5*X^7 + (Q*H)^7*X^4 + (Q*H)^8*X^2) ∨
      (Q*H)^10 ≤ 10^30*((Q*H)^5*X^7 + (Q*H)^7*X^4 + (Q*H)^8*X^2) := by
    rw [hT]
    rcases le_total (24*a) (10*(u+a)) with h | h
    · left; rw [min_eq_left h] at hlow; rw [hHd, ← pow_mul, mul_comm a 24]; exact hlow.trans harch
    · right; rw [min_eq_right h] at hlow; rw [← pow_mul, mul_comm (u+a) 10]; exact hlow.trans harch
  -- to the reals, with one constant `c = 10^30`
  have hc17 : (2:ℤ)^17 ≤ 10^30 := by norm_num
  have m1 : 0 ≤ Q*H^2*K := by positivity
  have m2 : 0 ≤ H^3*K^3 + Q*H^2*K := by positivity
  have m3 : 0 ≤ Q*H + H^4*K^4 := by positivity
  have w21 := u21.trans (mul_le_mul_of_nonneg_right hc17 m1)
  have w31 := u31.trans (mul_le_mul_of_nonneg_right hc17 m2)
  have w40 := u40.trans (mul_le_mul_of_nonneg_right hc17 m3)
  have e1 : (H:ℝ)^4 ≤ (10^30:ℝ)*(Q*H^2*K) ∨ 2*((Q:ℝ)*H)^2 ≤ (10^30:ℝ)*(Q*H^2*K) := by
    rcases l21 with h | h
    · left; exact_mod_cast h.trans w21
    · right; exact_mod_cast h.trans w21
  have e2 : (H:ℝ)^5 ≤ (10^30:ℝ)*(H^3*K^3 + Q*H^2*K) ∨
      2*((Q:ℝ)*H)^2 ≤ (10^30:ℝ)*(H^3*K^3 + Q*H^2*K) := by
    rcases l31 with h | h
    · left; exact_mod_cast h.trans w31
    · right; exact_mod_cast h.trans w31
  have e3 : (H:ℝ)^5 ≤ (10^30:ℝ)*(Q*H + H^4*K^4) ∨ 2*((Q:ℝ)*H)^2 ≤ (10^30:ℝ)*(Q*H + H^4*K^4) := by
    rcases l40 with h | h
    · left; exact_mod_cast h.trans w40
    · right; exact_mod_cast h.trans w40
  have e4 : (H:ℝ)^24 ≤ (10^30:ℝ)*(((Q:ℝ)*H)^5*(H*K)^7 + ((Q:ℝ)*H)^7*(H*K)^4 + ((Q:ℝ)*H)^8*(H*K)^2) ∨
      ((Q:ℝ)*H)^10 ≤ (10^30:ℝ)*(((Q:ℝ)*H)^5*(H*K)^7 + ((Q:ℝ)*H)^7*(H*K)^4 + ((Q:ℝ)*H)^8*(H*K)^2) := by
    rw [hX] at e4i
    rcases e4i with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hc := combine11 (H:ℝ) Q K (10^30) (by exact_mod_cast hH1) (by exact_mod_cast hQ1)
    (by exact_mod_cast hK1) (by norm_num) (by exact_mod_cast hHQ) (by exact_mod_cast hk) e1 e2 e3 e4
  have hcz : ((H:ℤ))^11 ≤ (3*10^30)^12 * Q^3 * K^11 := by exact_mod_cast hc
  have : ((3:ℤ)*10^30)^12 ≤ 2^1250 := by norm_num
  nlinarith only [hcz, this, mul_nonneg (show (0:ℤ) ≤ Q^3 by positivity) (show (0:ℤ) ≤ K^11 by positivity)]

/-- **The `25/11` end scale**: with `K · V < 45 Q² H` and `V ≥ QH`, `V^11 < 2^1312 Q^25`. -/
theorem end_scale_twentyfive (u a : ℕ) (A j K V : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hVge : (2:ℤ)^u * 2^a ≤ V) (hKV : K * V < 45 * ((2:ℤ)^u)^2 * 2^a) :
    V^11 < 2^1312 * ((2:ℤ)^u)^25 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  rw [← hQd, ← hHd] at hVge hKV
  have hKQ : K ≤ 45*Q := by
    have h1 := mul_le_mul_of_nonneg_left hVge (show 0 ≤ K by omega)
    have h2 : K*(Q*H) < (45*Q)*(Q*H) := by nlinarith only [h1, hKV]
    exact (lt_of_mul_lt_mul_right h2 (by positivity)).le
  have hr := scale_ratio_eleven u a A j K hau hA0 hj0 hj2 hD hK hK1 (by rw [← hQd]; exact hKQ)
  rw [← hQd, ← hHd] at hr
  rw [← hQd]
  have hV0 : 0 ≤ V := le_trans (by positivity) hVge
  have h7 : (K*V)^11 < (45*Q^2*H)^11 := pow_lt_pow_left₀ hKV (by positivity) (by norm_num)
  have h8 : (45*Q^2*H)^11 ≤ 45^11*Q^22 * (2^1250*Q^3*K^11) := by
    have : (45*Q^2*H)^11 = 45^11*Q^22*H^11 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hK11 : 0 < K^11 := by positivity
  have h9 : K^11 * V^11 < K^11 * (2^1312 * Q^25) := by
    have e : (45:ℤ)^11*Q^22*(2^1250*Q^3*K^11) ≤ K^11*(2^1312*Q^25) := by
      have : (45:ℤ)^11 ≤ 2^62 := by norm_num
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2^1250*Q^25*K^11 by positivity)
      nlinarith only [this]
    nlinarith only [h7, h8, e]
  exact lt_of_mul_lt_mul_left h9 hK11.le

end NormalNumbers.SqrtTwoRoutes.PairPadeCombined
