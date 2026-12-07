/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairPadeNorm

/-!
# Six forms: the integer core of the `11N/5` pair window

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

Setup as in `PairPadeNorm`: `Q = 2^u`, `H = 2^a`, `T = QH`, `B = 3HA + j`, `X = HK`, `Y = 18T²`,
`X = Y + j² − B²`.  Log coordinates (natural logs): `h, q, k, b` for `H, Q, K, B`, and
`s = h + k = log X`, `t = q + h = log T`.

Six forms cover the whole region `5(h − k) > q`.  In increasing `s/t` they are:

* the Padé orders `[5/2]` and `[4/2]` (new here, same mechanism as `PairPadeNorm`);
* the Padé order `[3/1]` (`PairPadeNorm.value31`);
* a small bivariate form `valueS`, with real leader `6jBX²`;
* the form `Φ₂₂` (`value22`), with real leader `−8jBX³`;
* the Padé order `[2/1]` (`PairPadeNorm.value21`).

For the bivariate forms, nonvanishing comes from a dominant real monomial (`positiveS`,
`positive22`).  Where it fails, the failure is itself a log-linear fact.  The 2-adic side uses
`D = Y − (B − j)² = 9H²(2Q² − A²)` (`identityS`, `identity22`).

The log-linear split (`lin_eleven`) uses the thresholds `s/t = 3/8, 9/20, 5/8, 7/10, 7/9`.
Each piece is valid on its closed interval, so `linarith` finds the additive constant directly: no
epsilon, no compactness.  The conclusion is `5h ≤ q + 5k + 34c`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairPadeEleven

open PairPadeNorm

set_option exponentiation.threshold 1024

/-! ### `[4/2]` and `[5/2]` (negated, so positive for large `X`) -/

/-- Minus the homogenized `[4/2]` Padé form of `√(1 − x)`. -/
def nvalue42 (B j X : ℤ) : ℤ :=
  112*B*X^2*j^3 - 448*B*X*j^5 + 384*B*j^7 + X^4 + 24*X^3*j^2 - 288*X^2*j^4 + 640*X*j^6 - 384*j^8

theorem identity42 (A H T j B X : ℤ) (hb : B=3*H*A+j) (hx : X=18*T^2+j^2-B^2) :
    nvalue42 B j X = H^7*(2187*A^7*(B + 7*j)) + 18*T^2*(-B^6 + B^4*X + 27*B^4*j^2 - 112*B^3*j^3
      - B^2*X^2 - 26*B^2*X*j^2 + 237*B^2*j^4 + 112*B*X*j^3 - 336*B*j^5 + X^3 + 25*X^2*j^2
      - 263*X*j^4 + 377*j^6) := by
  subst hb hx; unfold nvalue42; ring

theorem positive42 (B j X : ℤ) (hb : 0 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X) :
    0 < nvalue42 B j X := by
  have h1 : 0 ≤ B*X*(X-16) := mul_nonneg (mul_nonneg hb (by omega)) (by omega)
  have hX2 : 4608 ≤ X^2 := by nlinarith
  have h2 : 0 ≤ X^2*(X^2-4608) := mul_nonneg (sq_nonneg X) (by omega)
  have h3 : 0 ≤ X^3 := by positivity
  unfold nvalue42
  interval_cases j <;> nlinarith only [h1, h2, h3, hx, hb]

theorem upper42 (B j X : ℤ) (hb : 0 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X) :
    nvalue42 B j X ≤ 2^12*(X^4 + B*X^2) := by
  have hX2 : 49152 ≤ X^2 := by nlinarith
  have hX3 : 40960 ≤ X^3 := by nlinarith
  have h1 : 0 ≤ B*(X^2-49152) := mul_nonneg hb (by omega)
  have h2 : 0 ≤ X^3*(X-96) := mul_nonneg (by positivity) (by omega)
  have h3 : 0 ≤ X*(X^3-40960) := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ B*X := mul_nonneg hb (by omega)
  have h5 : 0 ≤ B*X^2 := by positivity
  unfold nvalue42
  interval_cases j <;> nlinarith only [h1, h2, h3, h4, h5, hx, hb, sq_nonneg X]

/-- Minus the homogenized `[5/2]` Padé form of `√(1 − x)`. -/
def nvalue52 (B j X : ℤ) : ℤ :=
  672*B*X^2*j^5 - 2304*B*X*j^7 + 1792*B*j^9 + X^5 + 10*X^4*j^2 + 160*X^3*j^4 - 1600*X^2*j^6
    + 3200*X*j^8 - 1792*j^10

theorem identity52 (A H T j B X : ℤ) (hb : B=3*H*A+j) (hx : X=18*T^2+j^2-B^2) :
    nvalue52 B j X = H^8*(6561*A^8*(-B^2 - 8*B*j - 21*j^2)) + 18*T^2*(B^8 - B^6*X - 14*B^6*j^2
      + B^4*X^2 + 13*B^4*X*j^2 + 196*B^4*j^4 - 672*B^3*j^5 - B^2*X^3 - 12*B^2*X^2*j^2
      - 183*B^2*X*j^4 + 1246*B^2*j^6 + 672*B*X*j^5 - 1632*B*j^7 + X^4 + 11*X^3*j^2
      + 171*X^2*j^4 - 1429*X*j^6 + 1771*j^8) := by
  subst hb hx; unfold nvalue52; ring

theorem positive52 (B j X : ℤ) (hb : 0 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X) :
    0 < nvalue52 B j X := by
  have h1 : 0 ≤ B*X*(X-14) := mul_nonneg (mul_nonneg hb (by omega)) (by omega)
  have h2 : 0 ≤ X^2*(X-40) := mul_nonneg (sq_nonneg X) (by omega)
  have h3 : 0 ≤ X^4 := by positivity
  have h4 : 0 ≤ X^3 := by positivity
  unfold nvalue52
  interval_cases j <;> nlinarith only [h1, h2, h3, h4, hx, hb]

theorem upper52 (B j X : ℤ) (hb : 0 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X) :
    nvalue52 B j X ≤ 2^16*(X^5 + B*X^2) := by
  have hX2 : 917504 ≤ X^2*12 := by nlinarith
  have hX4 : 819200 ≤ X^4 := by nlinarith
  have h1 : 0 ≤ B*(12*X^2-917504) := mul_nonneg hb (by omega)
  have h2 : 0 ≤ X^4*(X-40) := mul_nonneg (by positivity) (by omega)
  have h2' : 0 ≤ X^3*(X^2-2560) := mul_nonneg (by positivity) (by nlinarith)
  have h3 : 0 ≤ X*(X^4-819200) := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ B*X := mul_nonneg hb (by omega)
  have h5 : 0 ≤ B*X^2 := by positivity
  unfold nvalue52
  interval_cases j <;> nlinarith only [h1, h2, h2', h3, h4, h5, hx, hb, sq_nonneg X]

/-! ### The small bivariate form -/

/-- The form clearing the slope `s/t = 2/3`; real leader `6jBX²`. -/
def valueS (X Y B j : ℤ) : ℤ :=
  -32*j^6 + 48*j^4*X - 18*j^2*X^2 + X^3 - 16*j^4*Y +
    B*(32*j^5 - 32*j^3*X + 6*j*X^2)

/-- The identity `D³ − 12j²YD + 16j³uY`, with
`D = 9H²(2Q² − A²)`, `u = 3HA`, `Y = 18T²`. -/
theorem identityS (Q H A j B X Y : ℤ) (hb : B=3*H*A+j) (hy : Y=18*(Q*H)^2) (hx : X=Y+j^2-B^2) :
    valueS X Y B j = H^6*(729*(2*Q^2-A^2)^3) +
      18*(Q*H)^2*H*(48*j^3*A - 108*j^2*H*(2*Q^2-A^2)) := by
  subst hb hx hy; unfold valueS; ring

theorem positiveS (B j X Y : ℤ) (hb : 128 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X)
    (hdom : 256*Y ≤ B*X^2) : 0 < valueS X Y B j := by
  have h1 : 0 ≤ B*X*(X-256) := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have h2 : 0 ≤ X^2*(B-72) := mul_nonneg (sq_nonneg X) (by omega)
  have h3 : 2048 ≤ B*X^2 := by nlinarith
  have h4 : 0 ≤ X^3 := by positivity
  unfold valueS
  interval_cases j <;> nlinarith only [h1, h2, h3, h4, hx, hb, hdom]

theorem upperS (B j X Y : ℤ) (hb : 128 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 288 ≤ X)
    (hy : 0 ≤ Y) (hXB : X ≤ B) : valueS X Y B j ≤ 2^6*(B*X^2) := by
  have h1 : X^3 ≤ B*X^2 := by nlinarith [mul_le_mul_of_nonneg_left hXB (sq_nonneg X)]
  have h3 : 768*X ≤ B*X^2 := by
    have := mul_le_mul_of_nonneg_left (show (768:ℤ) ≤ B*X by nlinarith) (show 0 ≤ X by omega)
    nlinarith only [this]
  have h4 : 1024*B ≤ B*X^2 := by
    have := mul_le_mul_of_nonneg_left (show (1024:ℤ) ≤ X^2 by nlinarith) (show 0 ≤ B by omega)
    nlinarith only [this]
  have h5 : 0 ≤ B*X := mul_nonneg (by omega) (by omega)
  have h6 : 0 ≤ B*X^2 := by positivity
  unfold valueS
  interval_cases j <;> nlinarith only [h1, h3, h4, h5, h6, hy, sq_nonneg X, hx]

/-! ### The form `Φ₂₂`, negated -/

/-- Minus `Φ₂₂`; real leader `+8jBX³`. -/
def nvalue22 (X Y B j : ℤ) : ℤ :=
  128*j^8 - 256*j^6*X + 160*j^4*X^2 - 32*j^2*X^3 + X^4 + 192*j^6*Y - 128*j^4*X*Y
    + B*(-128*j^7 + 192*j^5*X - 80*j^3*X^2 + 8*j*X^3 - 128*j^5*Y)

/-- The identity `−D⁴ + 24j²YD² − 64j³uYD + 48j⁴Y²`,
negated, with `D = 9H²(2Q² − A²)`. -/
theorem identity22 (Q H A j B X Y : ℤ) (hb : B=3*H*A+j) (hy : Y=18*(Q*H)^2) (hx : X=Y+j^2-B^2) :
    nvalue22 X Y B j = H^8*(6561*(2*Q^2-A^2)^4) +
      18*(Q*H)^2*H^3*(1728*j^3*A*(2*Q^2-A^2) - 1944*j^2*H*(2*Q^2-A^2)^2) +
      (Q*H)^4*(-15552*j^4) := by
  subst hb hx hy; unfold nvalue22; ring

theorem positive22 (B j X Y : ℤ) (hb : 128 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 1024 ≤ X)
    (hy : 0 ≤ Y) (hdom1 : 2048*Y ≤ B*X^2) (hdom2 : 4096*Y ≤ X^3) : 0 < nvalue22 X Y B j := by
  have hB0 : 0 ≤ B := by omega
  have hX0 : 0 ≤ X := by omega
  have e1 : 640*(B*X^2) ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left (show (640:ℤ) ≤ X by omega) (show 0 ≤ B*X^2 by positivity)
    nlinarith only [this]
  have e2 : 2048*(X*Y) ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left hdom1 hX0; nlinarith only [this]
  have e3 : 4096*(B*Y) ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left hdom2 hB0; nlinarith only [this]
  have e4 : 128*X^3 ≤ B*X^3 := mul_le_mul_of_nonneg_right hb (by positivity)
  have hX2 : 16384 ≤ X^2 := by nlinarith
  have e5 : 16384*X ≤ X^4 := by
    have := mul_le_mul_of_nonneg_left (show (16384:ℤ) ≤ X^3 by nlinarith) hX0; nlinarith only [this]
  have e6 : 16384*B ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left (show (16384:ℤ) ≤ X^3 by nlinarith) hB0; nlinarith only [this]
  have p1 : 0 ≤ B*X := mul_nonneg hB0 hX0
  have p2 : 0 ≤ X*Y := mul_nonneg hX0 hy
  have p3 : 0 ≤ B*X^3 := by positivity
  have p4 : 0 ≤ B*X^2 := by positivity
  have p5 : 0 ≤ X^2 := sq_nonneg X
  unfold nvalue22
  interval_cases j <;> nlinarith only [e1, e2, e3, e4, e5, e6, p1, p2, p3, p4, p5, hy, hX0]

theorem upper22 (B j X Y : ℤ) (hb : 128 ≤ B) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hx : 1024 ≤ X)
    (hy : 0 ≤ Y) (hdom2 : 4096*Y ≤ X^3) (hXB : X ≤ B) : nvalue22 X Y B j ≤ 2^7*(B*X^3) := by
  have hB0 : 0 ≤ B := by omega
  have hX0 : 0 ≤ X := by omega
  have e1 : X^4 ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left hXB (show 0 ≤ X^3 by positivity); nlinarith only [this]
  have e2 : 4096*Y ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ B by omega) (show 0 ≤ X^3 by positivity)
    nlinarith only [this, hdom2]
  have e3 : 2560*X^2 ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left (show (2560:ℤ) ≤ B*X by nlinarith) (sq_nonneg X)
    nlinarith only [this]
  have e4 : 6144*(B*X) ≤ B*X^3 := by
    have := mul_le_mul_of_nonneg_left (show (6144:ℤ) ≤ X^2 by nlinarith) (mul_nonneg hB0 hX0)
    nlinarith only [this]
  have e5 : 32768 ≤ B*X^3 := by
    have : (1024:ℤ)^3 ≤ X^3 := pow_le_pow_left₀ (by norm_num) hx 3
    nlinarith only [this, hb]
  have p1 : 0 ≤ B*Y := mul_nonneg hB0 hy
  have p2 : 0 ≤ X*Y := mul_nonneg hX0 hy
  have p3 : 0 ≤ B*X^2 := by positivity
  have p4 : 0 ≤ X^3 := by positivity
  have p5 : 0 ≤ X := hX0
  unfold nvalue22
  interval_cases j <;> nlinarith only [e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, hy, hB0]

/-! ### Dyadic lower bounds with several terms -/

/-- A positive sum of three dyadically weighted terms is at least the smallest weight. -/
theorem dyadic_lower3 (e1 e2 e3 : ℕ) (Z F1 F2 F3 : ℤ) (hpos : 0 < Z)
    (hz : Z = (2:ℤ)^e1 * F1 + (2:ℤ)^e2 * F2 + (2:ℤ)^e3 * F3) :
    (2:ℤ)^e1 ≤ Z ∨ (2:ℤ)^e2 ≤ Z ∨ (2:ℤ)^e3 ≤ Z := by
  have key : ∀ e, e ≤ e1 → e ≤ e2 → e ≤ e3 → (2:ℤ)^e ≤ Z := by
    intro e h1 h2 h3
    apply Int.le_of_dvd hpos
    rw [hz]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 h1) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 h2) _)) (dvd_mul_of_dvd_left (pow_dvd_pow 2 h3) _)
  rcases le_total e1 e2 with a | a <;> rcases le_total e1 e3 with b | b <;>
    rcases le_total e2 e3 with c | c
  all_goals first
    | exact Or.inl (key e1 le_rfl (by omega) (by omega))
    | exact Or.inr (Or.inl (key e2 (by omega) le_rfl (by omega)))
    | exact Or.inr (Or.inr (key e3 (by omega) (by omega) le_rfl))

/-! ### The log-linear split -/

/-- **The six-form split.**  Natural logs `h, q, k, b` of `H, Q, K, B`, a common slack `c`,
`s = h + k`, `t = q + h`.  Each `P` is one form's lower bound against its upper bound. -/
theorem lin_eleven (h q k b c : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hHQ : h ≤ q + c) (hB1 : q + h ≤ b) (hB2 : b ≤ q + h + c)
    (P52 : (8*h ≤ c + 5*(h+k) ∨ 8*h ≤ c + b + 2*(h+k)) ∨
      (2*(q+h) ≤ c + 5*(h+k) ∨ 2*(q+h) ≤ c + b + 2*(h+k)))
    (P42 : (7*h ≤ c + 4*(h+k) ∨ 7*h ≤ c + b + 2*(h+k)) ∨
      (2*(q+h) ≤ c + 4*(h+k) ∨ 2*(q+h) ≤ c + b + 2*(h+k)))
    (P31 : (5*h ≤ c + 3*(h+k) ∨ 5*h ≤ c + b + (h+k)) ∨
      (2*(q+h) ≤ c + 3*(h+k) ∨ 2*(q+h) ≤ c + b + (h+k)))
    (P21 : (4*h ≤ c + 2*(h+k) ∨ 4*h ≤ c + b + (h+k)) ∨
      (2*(q+h) ≤ c + 2*(h+k) ∨ 2*(q+h) ≤ c + b + (h+k)))
    (PS : (b ≤ (h+k) + c ∨ b + 2*(h+k) ≤ 2*(q+h) + c) ∨
      (6*h ≤ c + b + 2*(h+k) ∨ h + 2*(q+h) ≤ c + b + 2*(h+k)))
    (P22 : (b ≤ (h+k) + c ∨ b + 2*(h+k) ≤ 2*(q+h) + c ∨ 3*(h+k) ≤ 2*(q+h) + c) ∨
      (8*h ≤ c + b + 3*(h+k) ∨ 3*h + 2*(q+h) ≤ c + b + 3*(h+k) ∨ 4*(q+h) ≤ c + b + 3*(h+k))) :
    5*h ≤ q + 5*k + 34*c := by
  rcases le_total (8*(h+k)) (3*(q+h)) with s1 | s1
  · rcases P52 with (p|p)|(p|p) <;> linarith
  rcases le_total (20*(h+k)) (9*(q+h)) with s2 | s2
  · rcases P42 with (p|p)|(p|p) <;> linarith
  rcases le_total (8*(h+k)) (5*(q+h)) with s3 | s3
  · rcases P31 with (p|p)|(p|p) <;> linarith
  rcases le_total (10*(h+k)) (7*(q+h)) with s4 | s4
  · rcases PS with (p|p)|(p|p) <;> linarith
  rcases le_total (9*(h+k)) (7*(q+h)) with s5 | s5
  · rcases P22 with (p|p|p)|(p|p|p) <;> linarith
  · rcases P21 with (p|p)|(p|p) <;> linarith

/-! ### From integers to logs -/

section Logs
open Real


/-- One Padé form, to logs: `min(H^N, 2T²) ≤ Z ≤ C(X^n + BX^m)`. -/
theorem uni_log (H T X B Z C c h q k b : ℝ) (N n m : ℕ) (hH : 0 < H) (hT : 0 < T) (hX : 0 < X)
    (hB : 0 < B) (hC : 0 < C) (lh : log H = h) (lt : log T = q + h) (lx : log X = h + k)
    (lb : log B = b) (hc : log (2*C) ≤ c)
    (hlo : H^N ≤ Z ∨ 2*T^2 ≤ Z) (hup : Z ≤ C*(X^n + B*X^m)) :
    ((N:ℝ)*h ≤ c + n*(h+k) ∨ (N:ℝ)*h ≤ c + b + m*(h+k)) ∨
      (2*(q+h) ≤ c + n*(h+k) ∨ 2*(q+h) ≤ c + b + m*(h+k)) := by
  have hZ : 0 < Z := by
    rcases hlo with h1 | h1
    · exact lt_of_lt_of_le (by positivity) h1
    · exact lt_of_lt_of_le (by positivity) h1
  have hup2 : Z ≤ 2*C*X^n ∨ Z ≤ 2*C*(B*X^m) := by
    rcases le_total (X^n) (B*X^m) with h1 | h1
    · right; nlinarith
    · left; nlinarith
  have up : log Z ≤ c + n*(h+k) ∨ log Z ≤ c + b + m*(h+k) := by
    rcases hup2 with h1 | h1
    · left
      have := log_le_log hZ h1
      rw [log_mul (by positivity) (by positivity), log_pow, lx] at this; linarith
    · right
      have := log_le_log hZ h1
      rw [log_mul (by positivity) (by positivity), log_mul hB.ne' (by positivity), log_pow, lx,
        lb] at this; linarith
  have lo : (N:ℝ)*h ≤ log Z ∨ 2*(q+h) ≤ log Z := by
    rcases hlo with h1 | h1
    · left; have := log_le_log (by positivity) h1; rw [log_pow, lh] at this; exact this
    · right; have := log_le_log (by positivity) h1
      rw [log_mul (by norm_num) (by positivity), log_pow, lt] at this
      have : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
      push_cast at *; linarith
  rcases lo with l | l <;> rcases up with u | u
  · exact Or.inl (Or.inl (l.trans u))
  · exact Or.inl (Or.inr (l.trans u))
  · exact Or.inr (Or.inl (l.trans u))
  · exact Or.inr (Or.inr (l.trans u))

/-- The small bivariate form, to logs: either domination fails, or `Z` sits between its
dyadic floor and `C₂BX²`. -/
theorem small_log (H T X B Z C1 C2 c h q k b : ℝ) (hH : 0 < H) (hT : 0 < T) (hX : 0 < X)
    (hB : 0 < B) (hC1 : 0 < C1) (hC2 : 0 < C2) (lh : log H = h) (lt : log T = q + h)
    (lx : log X = h + k) (lb : log B = b) (hc0 : 0 ≤ c) (hc1 : log C1 ≤ c) (hc2 : log C2 ≤ c)
    (hd : (B < X ∨ B*X^2 < C1*T^2) ∨ ((H^6 ≤ Z ∨ H*T^2 ≤ Z) ∧ Z ≤ C2*(B*X^2))) :
    (b ≤ (h+k) + c ∨ b + 2*(h+k) ≤ 2*(q+h) + c) ∨
      (6*h ≤ c + b + 2*(h+k) ∨ h + 2*(q+h) ≤ c + b + 2*(h+k)) := by
  rcases hd with (d | d) | ⟨d, du⟩
  · left; left
    have := log_le_log hB d.le; rw [lx, lb] at this; linarith
  · left; right
    have := log_le_log (by positivity) d.le
    rw [log_mul hB.ne' (by positivity), log_pow, log_mul hC1.ne' (by positivity), log_pow, lx, lb,
      lt] at this
    push_cast at this; linarith
  · right
    have hZ : 0 < Z := by
      rcases d with h1 | h1
      · exact lt_of_lt_of_le (by positivity) h1
      · exact lt_of_lt_of_le (by positivity) h1
    have u := log_le_log hZ du
    rw [log_mul hC2.ne' (by positivity), log_mul hB.ne' (by positivity), log_pow, lx, lb] at u
    push_cast at u
    rcases d with h1 | h1
    · left; have := log_le_log (by positivity) h1; rw [log_pow, lh] at this; push_cast at this
      linarith
    · right; have := log_le_log (by positivity) h1
      rw [log_mul hH.ne' (by positivity), log_pow, lh, lt] at this; push_cast at this; linarith

/-- `Φ₂₂`, to logs. -/
theorem phi_log (H T X B Z C1 C2 C3 c h q k b : ℝ) (hH : 0 < H) (hT : 0 < T) (hX : 0 < X)
    (hB : 0 < B) (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3) (lh : log H = h)
    (lt : log T = q + h) (lx : log X = h + k) (lb : log B = b) (hc0 : 0 ≤ c) (hc1 : log C1 ≤ c)
    (hc2 : log C2 ≤ c) (hc3 : log C3 ≤ c)
    (hd : (B < X ∨ B*X^2 < C1*T^2 ∨ X^3 < C3*T^2) ∨
      ((H^8 ≤ Z ∨ H^3*T^2 ≤ Z ∨ T^4 ≤ Z) ∧ Z ≤ C2*(B*X^3))) :
    (b ≤ (h+k) + c ∨ b + 2*(h+k) ≤ 2*(q+h) + c ∨ 3*(h+k) ≤ 2*(q+h) + c) ∨
      (8*h ≤ c + b + 3*(h+k) ∨ 3*h + 2*(q+h) ≤ c + b + 3*(h+k) ∨
        4*(q+h) ≤ c + b + 3*(h+k)) := by
  rcases hd with (d | d | d) | ⟨d, du⟩
  · left; left
    have := log_le_log hB d.le; rw [lx, lb] at this; linarith
  · left; right; left
    have := log_le_log (by positivity) d.le
    rw [log_mul hB.ne' (by positivity), log_pow, log_mul hC1.ne' (by positivity), log_pow, lx, lb,
      lt] at this
    push_cast at this; linarith
  · left; right; right
    have := log_le_log (by positivity) d.le
    rw [log_pow, log_mul hC3.ne' (by positivity), log_pow, lx, lt] at this
    push_cast at this; linarith
  · right
    have hZ : 0 < Z := by
      rcases d with h1 | h1 | h1
      · exact lt_of_lt_of_le (by positivity) h1
      · exact lt_of_lt_of_le (by positivity) h1
      · exact lt_of_lt_of_le (by positivity) h1
    have u := log_le_log hZ du
    rw [log_mul hC2.ne' (by positivity), log_mul hB.ne' (by positivity), log_pow, lx, lb] at u
    push_cast at u
    rcases d with h1 | h1 | h1
    · left; have := log_le_log (by positivity) h1; rw [log_pow, lh] at this; push_cast at this
      linarith
    · right; left; have := log_le_log (by positivity) h1
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow, lh, lt] at this
      push_cast at this; linarith
    · right; right; have := log_le_log (by positivity) h1
      rw [log_pow, lt] at this; push_cast at this; linarith

end Logs

/-! ### The end-scale bound -/

/-- **`H^5 ≤ 2^578 Q K^5`** from the six forms, for dyadic `Q = 2^u`, `H = 2^a`. -/
theorem scale_ratio_five (u a : ℕ) (A j K : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hKQ : K ≤ 45*(2:ℤ)^u) :
    ((2:ℤ)^a)^5 ≤ 2^578 * (2:ℤ)^u * K^5 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  rw [← hQd] at hD hK hKQ ⊢
  rw [← hHd] at hK ⊢
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  have hK5 : 1 ≤ K^5 := one_le_pow₀ hK1
  have h578 : (1:ℤ) ≤ 2^578 := one_le_pow₀ (by norm_num)
  have hbig : (1:ℤ) ≤ 2^578 * Q := by nlinarith only [hQ1, h578]
  have hHQ : H ≤ 2*Q := by
    rw [hHd, hQd, show (2:ℤ)*2^u = 2^(u+1) by ring]; exact pow_le_pow_right₀ (by norm_num) hau
  -- `j = 0`: `K = 9HD ≥ 9H`
  rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj1
  · subst hj
    have hHK : H ≤ K := by nlinarith only [hK, hD, hH1]
    have := pow_le_pow_left₀ (by omega) hHK 5
    nlinarith only [this, hbig, hK5]
  -- small `H`
  rcases (show H < 1024 ∨ 1024 ≤ H by omega) with hs | hs
  · have h5 : H^5 ≤ 1024^5 := pow_le_pow_left₀ (by omega) hs.le 5
    have h6 : (1024:ℤ)^5 ≤ 2^578 := by norm_num
    have h7 : (2:ℤ)^578 ≤ 2^578*Q := le_mul_of_one_le_right (by positivity) hQ1
    have h8 : (2:ℤ)^578*Q ≤ 2^578*Q*K^5 := le_mul_of_one_le_right (by positivity) hK5
    linarith only [h5, h6, h7, h8]
  -- `A ≥ Q`, else `K ≥ 9HQ² − 12Q > 45Q`
  have hAQ : Q ≤ A := by
    by_contra hlt
    push Not at hlt
    have hA2 : A^2 ≤ (Q-1)^2 := pow_le_pow_left₀ hA0 (by omega) 2
    have hD2 : Q^2 ≤ 2*Q^2 - A^2 := by nlinarith only [hA2, hQ1]
    have h1 : 1024*Q^2 ≤ H*(2*Q^2 - A^2) :=
      mul_le_mul hs hD2 (by positivity) (by omega)
    have h2 : A*j ≤ 2*Q := by nlinarith only [hlt, hj2, hA0, hj1]
    nlinarith only [h1, h2, hK, hKQ, hQ1]
  -- the main case
  obtain ⟨B, hB⟩ : ∃ B, B = 3*H*A + j := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = H*K := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 18*(Q*H)^2 := ⟨_, rfl⟩
  have hx : X = 18*(Q*H)^2 + j^2 - B^2 := by rw [hX, hB, hK]; ring
  have hxy : X = Y + j^2 - B^2 := by rw [hY]; exact hx
  have hA2 : 2*A < 3*Q := by nlinarith only [hD, hA0, hQ1]
  have hB3 : 3*(Q*H) ≤ B := by rw [hB]; nlinarith only [hAQ, hH1, hj0]
  have hB7 : B ≤ 7*(Q*H) := by
    have : 2*B < 13*Q*H := by
      rw [hB]; nlinarith only [mul_lt_mul_of_pos_left hA2 (show 0 < 3*H by omega), hj2,
        mul_le_mul hQ1 hH1 zero_le_one (by omega)]
    have : 0 ≤ Q*H := by positivity
    linarith
  have hQH : 1024 ≤ Q*H := by nlinarith only [hQ1, hs]
  have hB0 : 128 ≤ B := by omega
  have hX0 : 1024 ≤ X := by rw [hX]; nlinarith only [hs, hK1]
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hj4 : j^2 ≤ 4 := by nlinarith only [hj1, hj2]
  have hT : Q*H = 2^(u+a) := by rw [hQd, hHd, pow_add]
  -- the four Padé forms: `min(H^N, 2T²) ≤ Z ≤ C(X^n + BX^m)`
  have l52 := dyadic_lower a (u+a) 8 (nvalue52 B j X) _ _
    (positive52 B j X (by omega) hj1 hj2 (by omega))
    (by rw [identity52 A H (Q*H) j B X hB hx, hT, hHd])
  have l42 := dyadic_lower a (u+a) 7 (nvalue42 B j X) _ _
    (positive42 B j X (by omega) hj1 hj2 (by omega))
    (by rw [identity42 A H (Q*H) j B X hB hx, hT, hHd])
  have l31 := dyadic_lower a (u+a) 5 (value31 B j X) _ _
    (positive31 B j X (by omega) hj0 (by omega) (by nlinarith only [hj4, hX0]))
    (by rw [identity31 A H (Q*H) j B X hB hx, hT, hHd])
  have l21 := dyadic_lower a (u+a) 4 (value21 B j X) _ _
    (positive21 B j X (by omega) hj0 (by omega) (by nlinarith only [hj4, hX0]))
    (by rw [identity21 A H (Q*H) j B X hB hx, hT, hHd])
  rw [← hHd, ← hT] at l52 l42 l31 l21
  have u52 := upper52 B j X (by omega) hj1 hj2 (by omega)
  have u42 := upper42 B j X (by omega) hj1 hj2 (by omega)
  have hBX : 0 ≤ B*X := by positivity
  have u31 : value31 B j X ≤ 2^13*(X^3 + B*X) := by
    have := upper31 B j X (by omega) hj0 hj2 (by omega)
    nlinarith only [this, hBX, pow_nonneg (show 0 ≤ X by omega) 3]
  have u21 : value21 B j X ≤ 2^4*(X^2 + B*X) := by
    have := upper21 B j X (by omega) hj0 hj2 (by omega) (by nlinarith only [hj4, hX0])
    have : 128 ≤ B*X := by nlinarith only [hB0, hX0]
    nlinarith only [this, hBX, sq_nonneg X, upper21 B j X (by omega) hj0 hj2 (by omega)
      (by nlinarith only [hj4, hX0])]
  -- the small bivariate form
  have dS : (B < X ∨ B*X^2 < 4608*(Q*H)^2) ∨
      ((H^6 ≤ valueS X Y B j ∨ H*(Q*H)^2 ≤ valueS X Y B j) ∧
        valueS X Y B j ≤ 2^6*(B*X^2)) := by
    by_cases hd : X ≤ B ∧ 256*Y ≤ B*X^2
    · right
      have hpos := positiveS B j X Y hB0 hj1 hj2 (by omega) hd.2
      have hl := dyadic_lower3 (6*a) (2*(u+a)+a) (2*(u+a)+a) (valueS X Y B j)
        (729*(2*Q^2-A^2)^3) (18*(48*j^3*A - 108*j^2*H*(2*Q^2-A^2))) 0 hpos
        (by rw [identityS Q H A j B X Y hB hY hxy, hHd, hQd]; ring)
      refine ⟨?_, upperS B j X Y hB0 hj1 hj2 (by omega) hY0 hd.1⟩
      have e1 : (2:ℤ)^(6*a) = H^6 := by rw [hHd]; ring
      have e2 : (2:ℤ)^(2*(u+a)+a) = H*(Q*H)^2 := by rw [hHd, hQd]; ring
      rw [e1, e2] at hl
      rcases hl with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · left
      rw [not_and_or] at hd
      rcases hd with hd | hd
      · left; omega
      · right; rw [hY] at hd; push Not at hd; linarith
  -- `Φ₂₂`
  have d22 : (B < X ∨ B*X^2 < 36864*(Q*H)^2 ∨ X^3 < 73728*(Q*H)^2) ∨
      ((H^8 ≤ nvalue22 X Y B j ∨ H^3*(Q*H)^2 ≤ nvalue22 X Y B j ∨ (Q*H)^4 ≤ nvalue22 X Y B j) ∧
        nvalue22 X Y B j ≤ 2^7*(B*X^3)) := by
    by_cases hd : X ≤ B ∧ 2048*Y ≤ B*X^2 ∧ 4096*Y ≤ X^3
    · right
      have hpos := positive22 B j X Y hB0 hj1 hj2 hX0 hY0 hd.2.1 hd.2.2
      have hl := dyadic_lower3 (8*a) (2*(u+a)+3*a) (4*(u+a)) (nvalue22 X Y B j)
        (6561*(2*Q^2-A^2)^4) (18*(1728*j^3*A*(2*Q^2-A^2) - 1944*j^2*H*(2*Q^2-A^2)^2))
        (-15552*j^4) hpos
        (by rw [identity22 Q H A j B X Y hB hY hxy, hHd, hQd]; ring)
      refine ⟨?_, upper22 B j X Y hB0 hj1 hj2 hX0 hY0 hd.2.2 hd.1⟩
      have e1 : (2:ℤ)^(8*a) = H^8 := by rw [hHd]; ring
      have e2 : (2:ℤ)^(2*(u+a)+3*a) = H^3*(Q*H)^2 := by rw [hHd, hQd]; ring
      have e3 : (2:ℤ)^(4*(u+a)) = (Q*H)^4 := by rw [hHd, hQd]; ring
      rw [e1, e2, e3] at hl
      exact hl
    · left
      rw [not_and_or, not_and_or] at hd
      rcases hd with hd | hd | hd
      · left; omega
      · right; left; rw [hY] at hd; push Not at hd; linarith
      · right; right; rw [hY] at hd; push Not at hd; linarith
  -- to the reals
  have hHr : (0:ℝ) < H := by exact_mod_cast (show (0:ℤ) < H by omega)
  have hQr : (0:ℝ) < Q := by exact_mod_cast (show (0:ℤ) < Q by omega)
  have hKr : (0:ℝ) < K := by exact_mod_cast (show (0:ℤ) < K by omega)
  have hBr : (0:ℝ) < B := by exact_mod_cast (show (0:ℤ) < B by omega)
  have hXr : (0:ℝ) < X := by exact_mod_cast (show (0:ℤ) < X by omega)
  have hTr : (0:ℝ) < (Q:ℝ)*H := by positivity
  have lt : Real.log ((Q:ℝ)*H) = Real.log Q + Real.log H := Real.log_mul hQr.ne' hHr.ne'
  have lx : Real.log (X:ℝ) = Real.log H + Real.log K := by
    rw [show (X:ℝ) = (H:ℝ)*K by rw [hX]; push_cast; ring]; exact Real.log_mul hHr.ne' hKr.ne'
  set c := Real.log ((2:ℝ)^17) with hc
  have hc0 : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hcle : ∀ C : ℝ, 0 < C → C ≤ 2^17 → Real.log C ≤ c := fun C hC h => Real.log_le_log hC h
  have P52 := uni_log H ((Q:ℝ)*H) X B (nvalue52 B j X) (2^16) c (Real.log H) (Real.log Q)
    (Real.log K) (Real.log B) 8 5 2 hHr hTr hXr hBr (by norm_num) rfl (by rw [lt]) lx rfl
    (hcle _ (by norm_num) (by norm_num))
    (by rcases l52 with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
    (by exact_mod_cast u52)
  have P42 := uni_log H ((Q:ℝ)*H) X B (nvalue42 B j X) (2^12) c (Real.log H) (Real.log Q)
    (Real.log K) (Real.log B) 7 4 2 hHr hTr hXr hBr (by norm_num) rfl (by rw [lt]) lx rfl
    (hcle _ (by norm_num) (by norm_num))
    (by rcases l42 with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
    (by exact_mod_cast u42)
  have P31 := uni_log H ((Q:ℝ)*H) X B (value31 B j X) (2^13) c (Real.log H) (Real.log Q)
    (Real.log K) (Real.log B) 5 3 1 hHr hTr hXr hBr (by norm_num) rfl (by rw [lt]) lx rfl
    (hcle _ (by norm_num) (by norm_num))
    (by rcases l31 with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
    (by simpa using (show ((value31 B j X : ℤ) : ℝ) ≤ 2^13*((X:ℝ)^3 + B*X) by exact_mod_cast u31))
  have P21 := uni_log H ((Q:ℝ)*H) X B (value21 B j X) (2^4) c (Real.log H) (Real.log Q)
    (Real.log K) (Real.log B) 4 2 1 hHr hTr hXr hBr (by norm_num) rfl (by rw [lt]) lx rfl
    (hcle _ (by norm_num) (by norm_num))
    (by rcases l21 with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h)
    (by simpa using (show ((value21 B j X : ℤ) : ℝ) ≤ 2^4*((X:ℝ)^2 + B*X) by exact_mod_cast u21))
  have PS := small_log H ((Q:ℝ)*H) X B (valueS X Y B j) 4608 (2^6) c (Real.log H) (Real.log Q)
    (Real.log K) (Real.log B) hHr hTr hXr hBr (by norm_num) (by norm_num) rfl (by rw [lt])
    lx rfl hc0 (hcle _ (by norm_num) (by norm_num)) (hcle _ (by norm_num) (by norm_num))
    (by rcases dS with (h | h) | ⟨h | h, h'⟩
        · left; left; exact_mod_cast h
        · left; right; exact_mod_cast h
        · right; exact ⟨Or.inl (by exact_mod_cast h), by exact_mod_cast h'⟩
        · right; exact ⟨Or.inr (by exact_mod_cast h), by exact_mod_cast h'⟩)
  have P22 := phi_log H ((Q:ℝ)*H) X B (nvalue22 X Y B j) 36864 (2^7) 73728 c (Real.log H)
    (Real.log Q) (Real.log K) (Real.log B) hHr hTr hXr hBr (by norm_num) (by norm_num)
    (by norm_num) rfl (by rw [lt]) lx rfl hc0 (hcle _ (by norm_num) (by norm_num))
    (hcle _ (by norm_num) (by norm_num)) (hcle _ (by norm_num) (by norm_num))
    (by rcases d22 with (h | h | h) | ⟨h | h | h, h'⟩
        · left; left; exact_mod_cast h
        · left; right; left; exact_mod_cast h
        · left; right; right; exact_mod_cast h
        · right; exact ⟨Or.inl (by exact_mod_cast h), by exact_mod_cast h'⟩
        · right; exact ⟨Or.inr (Or.inl (by exact_mod_cast h)), by exact_mod_cast h'⟩
        · right; exact ⟨Or.inr (Or.inr (by exact_mod_cast h)), by exact_mod_cast h'⟩)
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at P52 P42 P31 P21
  -- the log facts on `H`, `Q`, `K`, `B`
  have hk : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have l2 : Real.log 2 ≤ c := by rw [hc]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hHQl : Real.log H ≤ Real.log Q + c := by
    have := Real.log_le_log hHr (show (H:ℝ) ≤ 2*Q by exact_mod_cast hHQ)
    rw [Real.log_mul (by norm_num) hQr.ne'] at this; linarith
  have hB1 : Real.log Q + Real.log H ≤ Real.log B := by
    have := Real.log_le_log hTr (show (Q:ℝ)*H ≤ B by
      have : ((3*(Q*H) : ℤ) : ℝ) ≤ B := by exact_mod_cast hB3
      push_cast at this; nlinarith)
    rw [lt] at this; exact this
  have hB2 : Real.log B ≤ Real.log Q + Real.log H + c := by
    have := Real.log_le_log hBr (show (B:ℝ) ≤ 7*(Q*H) by exact_mod_cast hB7)
    rw [Real.log_mul (by norm_num) hTr.ne', lt] at this
    have : Real.log 7 ≤ c := hcle _ (by norm_num) (by norm_num)
    linarith
  have key := lin_eleven (Real.log H) (Real.log Q) (Real.log K) (Real.log B) c hk hc0 hHQl hB1
    hB2 P52 P42 P31 P21 PS P22
  -- exponentiate
  have hfin : ((H:ℝ))^5 ≤ 2^578 * Q * K^5 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hQr.ne',
      Real.log_pow, Real.log_pow]
    rw [hc, Real.log_pow] at key
    push_cast at key ⊢
    linarith
  exact_mod_cast hfin

/-- **The `11/5` end scale**: with `K · V < 45 Q² H` and `V ≥ QH`, `V^5 < 2^606 Q^11`. -/
theorem end_scale_eleven (u a : ℕ) (A j K V : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hVge : (2:ℤ)^u * 2^a ≤ V) (hKV : K * V < 45 * ((2:ℤ)^u)^2 * 2^a) :
    V^5 < 2^606 * ((2:ℤ)^u)^11 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  rw [← hQd, ← hHd] at hVge hKV
  have hKQ : K ≤ 45*Q := by
    have h1 := mul_le_mul_of_nonneg_left hVge (show 0 ≤ K by omega)
    have h2 : K*(Q*H) < (45*Q)*(Q*H) := by nlinarith only [h1, hKV]
    exact (lt_of_mul_lt_mul_right h2 (by positivity)).le
  have hr := scale_ratio_five u a A j K hau hA0 hj0 hj2 hD hK hK1 (by rw [← hQd]; exact hKQ)
  rw [← hQd, ← hHd] at hr
  rw [← hQd]
  have hV0 : 0 ≤ V := le_trans (by positivity) hVge
  have h5 : (K*V)^5 < (45*Q^2*H)^5 := pow_lt_pow_left₀ hKV (by positivity) (by norm_num)
  have h6 : (45*Q^2*H)^5 ≤ 45^5*Q^10 * (2^578*Q*K^5) := by
    have : (45*Q^2*H)^5 = 45^5*Q^10*H^5 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hK5 : 0 < K^5 := by positivity
  have h9 : K^5 * V^5 < K^5 * (2^606 * Q^11) := by
    have e : (45:ℤ)^5*Q^10*(2^578*Q*K^5) ≤ K^5*(2^606*Q^11) := by
      have : (45:ℤ)^5 ≤ 2^28 := by norm_num
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2^578*Q^11*K^5 by positivity)
      nlinarith only [this]
    nlinarith only [h5, h6, e]
  exact lt_of_mul_lt_mul_left h9 hK5.le

#print axioms end_scale_eleven

end NormalNumbers.SqrtTwoRoutes.PairPadeEleven
