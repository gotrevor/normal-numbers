/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Padé congruences: the integer core of the `16N/7` pair window

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

Setup, as in `PairWindowNorm`: `Q = 2^u`, `H = 2^a` with `a ≤ u + 1`, `T = QH`, `A = ⌊Q√2⌋`,
`j ∈ {0, 1, 2}`, `B = 3HA + j`, `K = 9H(2Q² − A²) − 6Aj ≥ 1`, and `X = HK`.  Then
`B² = 18T² + j²(1 − x)` with `x = X/j²`, and `|x|₂ ≤ 1/H`.  So `B` agrees 2-adically with
`j√(1 − x)` modulo `T²/2`.

Take a Padé pair `P − Q·√(1 − x) = O(x^N)` and homogenize.  Then `Z = jP(x) − Q(x)B` equals its
value at `X = j² − B²` (the `T = 0` point, where `√(1 − x) = B/j` is rational) plus `18T²` times a
polynomial.  That value is a multiple of `(B − j)^N = (3HA)^N`.  So for dyadic scales
`min(H^N, 2T²) ≤ |Z|` (`dyadic_lower`), while `|Z| ≲ X^n + X^m T`.

* `[2/1]` is the `W` congruence (`value21`).
* `[3/1]` is new (`value31`).
* `[4/0]` is the Taylor truncation, the fourth identity (`value40`).

Exponent bookkeeping (base `Q`, `h = log H`, `k = log K`): these three orders already give
`H^7 ≲ Q² K^7` (`combine`), which is the optimum of all `[n/m]` orders, at `(h, k) = (5/7, 3/7)`.
With `K·2^(v−i) < 45Q` that is `2^(7v) ≲ Q^16` (`end_scale_sixteen`).

The method stops at `16/7` because the 2-adic precision is capped at `T²`: every further term
needs `T²` itself, and its 2-adic gain equals its real cost.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairPadeNorm

set_option exponentiation.threshold 512

/-! ### `[2/1]`: the `W` congruence -/

/-- The `[2/1]` Padé form of `√(1 − x)`, homogenized (`X = j²x`), outer factor `j` removed. -/
def value21 (B j X : ℤ) : ℤ := 4*j*B*(X-2*j^2) + X^2 - 8*j^2*X + 8*j^4

theorem identity21 (A H T j B X : ℤ) (hb : B=3*H*A+j) (hx : X=18*T^2+j^2-B^2) :
    value21 B j X = H^4*(81*A^4) + 18*T^2*(4*B*j + X + (j^2-B^2) - 8*j^2) := by
  subst hb hx; unfold value21; ring

theorem positive21 (B j X : ℤ) (hb : 0≤B) (hj : 0≤j) (hx : 0<X) (hsize : 8*j^2≤X) :
    0 < value21 B j X := by
  have h1 : 0 ≤ 4*j*B*(X-2*j^2) := by
    have : 0 ≤ X-2*j^2 := by nlinarith only [hsize, sq_nonneg j]
    positivity
  have h2 : 0 ≤ X*(X-8*j^2) := mul_nonneg hx.le (by linarith only [hsize])
  unfold value21
  nlinarith only [h1, h2, pow_nonneg hj 4, hx]

theorem upper21 (B j X : ℤ) (hb : 0≤B) (hj : 0≤j) (hj2 : j≤2) (hx : 0<X) (hsize : 8*j^2≤X) :
    value21 B j X ≤ 8*B*X + X^2 + 128 := by
  have hbx : 0 ≤ B*X := by positivity
  unfold value21
  interval_cases j <;> nlinarith only [hbx, hb, hx, hsize]

/-! ### `[3/1]`: the new order -/

/-- The `[3/1]` numerator, outer factor `j` removed. -/
def value31 (B j X : ℤ) : ℤ :=
  8*j^3*B*(5*X-8*j^2) + X^3+12*j^2*X^2-72*j^4*X+64*j^6

def diffQuot31 (B j X Y : ℤ) : ℤ :=
  X^2+X*Y+Y^2+12*j^2*(X+Y)-72*j^4+40*j^3*B

theorem difference31 (B j X Y : ℤ) :
    value31 B j X - value31 B j Y = (X-Y)*diffQuot31 B j X Y := by
  unfold value31 diffQuot31; ring

theorem at_zero_scale31 (B j : ℤ) :
    value31 B j (j^2-B^2) = -(B-j)^5*(B+5*j) := by unfold value31; ring

theorem identity31 (A H T j B X : ℤ) (hb : B=3*H*A+j) (hx : X=18*T^2+j^2-B^2) :
    value31 B j X = H^5*(-243*A^5*(B+5*j)) +
      18*T^2*diffQuot31 B j X (j^2-B^2) := by
  have h := difference31 B j X (j^2-B^2)
  rw [at_zero_scale31, show X-(j^2-B^2)=18*T^2 by linarith only [hx],
    show B-j=3*H*A by linarith only [hb]] at h
  linarith only [h]

theorem positive31 (B j X : ℤ) (hb : 0≤B) (hj : 0≤j) (hx : 0<X) (hsize : 72*j^2≤X) :
    0 < value31 B j X := by
  have hs : 0 ≤ 5*X-8*j^2 := by nlinarith only [hsize,sq_nonneg j]
  have hbx : 0 ≤ 8*j^3*B*(5*X-8*j^2) := by positivity
  have hq : 72*j^4*X ≤ 12*j^2*X^2 := by
    nlinarith only [mul_nonneg (show 0≤X-6*j^2 by nlinarith only [hsize,sq_nonneg j])
      (show 0≤12*j^2*X by positivity)]
  unfold value31
  linarith only [hbx,hq,pow_pos hx 3,pow_nonneg hj 6]

theorem upper31 (B j X : ℤ) (hb : 0≤B) (hj : 0≤j) (hj2 : j≤2) (hx : 0<X) :
    value31 B j X ≤ 5000*X^3+320*B*X := by
  have hx1 : X^2≤X^3 := by
    have hh := mul_nonneg (sq_nonneg X) (show 0≤X-1 by omega)
    nlinarith only [hh]
  have hx3 : 1≤X^3 := by have := pow_pos hx 3; omega
  have hbx : 0≤B*X := by positivity
  unfold value31
  interval_cases j <;> nlinarith only [hx1,hx3,hbx,hb,hx]

/-! ### `[4/0]`: the Taylor truncation (the fourth identity), sign flipped -/

/-- Minus the `[4/0]` numerator, outer factor `j` removed. -/
def value40 (B j X : ℤ) : ℤ :=
  128*j^7*B + 5*X^4 + 8*j^2*X^3 + 16*j^4*X^2 + 64*j^6*X - 128*j^8

theorem identity40 (A H T j B X : ℤ) (hb : B=3*H*A+j) (hx : X=18*T^2+j^2-B^2) :
    value40 B j X = H^5*(243*A^5*(5*B^3 + 25*B^2*j + 47*B*j^2 + 35*j^3)) +
      18*T^2*(5*X^3 + 5*X^2*(j^2-B^2) + 8*X^2*j^2 + 5*X*(j^2-B^2)^2 + 8*X*(j^2-B^2)*j^2
        + 16*X*j^4 + 5*(j^2-B^2)^3 + 8*(j^2-B^2)^2*j^2 + 16*(j^2-B^2)*j^4 + 64*j^6) := by
  subst hb hx; unfold value40; ring

theorem positive40 (B j X : ℤ) (hjb : j≤B) (hj : 0≤j) (hx : 0<X) : 0 < value40 B j X := by
  have h1 : 0 ≤ 128*j^7*(B-j) := mul_nonneg (by positivity) (by linarith only [hjb])
  have h4 : 0 < X^4 := by positivity
  unfold value40
  nlinarith only [h1, h4, pow_nonneg hj 2, pow_nonneg hj 4, pow_nonneg hj 6, pow_pos hx 3,
    pow_pos hx 2, hx, mul_nonneg (pow_nonneg hj 2) (pow_pos hx 3).le,
    mul_nonneg (pow_nonneg hj 4) (pow_pos hx 2).le, mul_nonneg (pow_nonneg hj 6) hx.le]

theorem upper40 (B j X : ℤ) (hb : 0≤B) (hj : 0≤j) (hj2 : j≤2) (hx : 0<X) :
    value40 B j X ≤ 16384*B + 5000*X^4 := by
  have hx1 : X^3 ≤ X^4 := by nlinarith only [mul_nonneg (pow_pos hx 3).le (show 0≤X-1 by omega)]
  have hx2 : X^2 ≤ X^3 := by nlinarith only [mul_nonneg (pow_pos hx 2).le (show 0≤X-1 by omega)]
  have hx3 : X ≤ X^2 := by nlinarith only [hx]
  unfold value40
  interval_cases j <;> nlinarith only [hx1, hx2, hx3, hb, hx]

/-! ### The dyadic gcd -/

/-- A positive `Z = H^N F + 18T² G` with dyadic `H = 2^a`, `T = 2^i` is at least
`min(H^N, 2T²)`. -/
theorem dyadic_lower (a i N : ℕ) (Z F G : ℤ) (hpos : 0 < Z)
    (hz : Z = ((2:ℤ)^a)^N * F + 18*((2:ℤ)^i)^2 * G) :
    ((2:ℤ)^a)^N ≤ Z ∨ 2*((2:ℤ)^i)^2 ≤ Z := by
  have e : (2:ℤ)*((2:ℤ)^i)^2 = 2^(2*i+1) := by ring
  rcases le_total (a*N) (2*i+1) with h | h
  · left
    apply Int.le_of_dvd hpos
    rw [hz]
    refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left ?_ _)
    rw [← pow_mul, show (18:ℤ)*((2:ℤ)^i)^2 = 9*2^(2*i+1) by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _
  · right
    apply Int.le_of_dvd hpos
    rw [hz, e]
    refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left ?_ _)
    · rw [← pow_mul]; exact pow_dvd_pow 2 h
    · rw [show (18:ℤ)*((2:ℤ)^i)^2 = 9*2^(2*i+1) by ring]; exact dvd_mul_left _ _

/-! ### The log-linear case split -/

/-- Log-linear case split (16/7): the three Padé lower bounds force `H^7 ≤ M Q² K^7`. -/
theorem combine (H Q K c : ℝ) (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (hHQ : H ≤ 2 * Q)
    (e1 : H ^ 4 ≤ c * (Q * H ^ 2 * K) ∨ 2 * (Q * H) ^ 2 ≤ c * (Q * H ^ 2 * K))
    (e2 : H ^ 5 ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K) ∨
      2 * (Q * H) ^ 2 ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K))
    (e3 : H ^ 5 ≤ c * (Q * H + H ^ 4 * K ^ 4) ∨ 2 * (Q * H) ^ 2 ≤ c * (Q * H + H ^ 4 * K ^ 4)) :
    H ^ 7 ≤ (2 * c) ^ 20 * Q ^ 2 * K ^ 7 := by
  have hH0 : 0 < H := by linarith
  have hQ0 : 0 < Q := by linarith
  have hK0 : 0 < K := by linarith
  have hc0 : 0 < c := by linarith
  -- logs
  have lH := Real.log_nonneg hH
  have lQ := Real.log_nonneg hQ
  have lK := Real.log_nonneg hK
  have lc := Real.log_nonneg hc
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ y → Real.log x ≤ Real.log y :=
    fun x y hx _ h => Real.log_le_log hx h
  -- split sums into the larger term
  have sum2 : ∀ a s t : ℝ, 0 ≤ s → 0 ≤ t → a ≤ c * (s + t) → a ≤ 2 * c * s ∨ a ≤ 2 * c * t := by
    intro a s t hs ht h
    rcases le_total s t with hst | hst
    · right; nlinarith
    · left; nlinarith
  have ex : ∀ a b : ℝ, 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b :=
    fun a b ha hb => Real.log_mul ha.ne' hb.ne'
  have ep : ∀ (a : ℝ) (n : ℕ), Real.log (a ^ n) = n * Real.log a := fun a n => Real.log_pow a n
  have hHQl : Real.log H ≤ Real.log 2 + Real.log Q := by
    rw [← ex _ _ (by norm_num) hQ0]; exact L _ _ hH0 (by positivity) hHQ
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [ex _ _ (by positivity) (by positivity), ex _ _ (by positivity) (by positivity), ep, ep, ep, ep,
    ex _ _ (by norm_num) hc0]
  push_cast
  -- turn each hypothesis into a disjunction of log-linear facts
  have f1 : 4 * Real.log H ≤ Real.log c + Real.log Q + 2 * Real.log H + Real.log K ∨
      Real.log 2 + 2 * Real.log Q + 2 * Real.log H ≤
        Real.log c + Real.log Q + 2 * Real.log H + Real.log K := by
    rcases e1 with h | h
    · left; have := L _ _ (by positivity) (by positivity) h
      rw [ep, ex _ _ hc0 (by positivity), ex _ _ (by positivity) hK0, ex _ _ hQ0 (by positivity),
        ep] at this; push_cast at this; linarith
    · right; have := L _ _ (by positivity) (by positivity) h
      rw [ex _ _ (by norm_num) (by positivity), ep, ex _ _ hQ0 hH0, ex _ _ hc0 (by positivity),
        ex _ _ (by positivity) hK0, ex _ _ hQ0 (by positivity), ep] at this
      push_cast at this; linarith
  have g2 : ∀ a : ℝ, 0 < a → a ≤ c * (H ^ 3 * K ^ 3 + Q * H ^ 2 * K) →
      Real.log a ≤ Real.log 2 + Real.log c + 3 * Real.log H + 3 * Real.log K ∨
      Real.log a ≤ Real.log 2 + Real.log c + Real.log Q + 2 * Real.log H + Real.log K := by
    intro a ha h
    rcases sum2 a _ _ (by positivity) (by positivity) h with h | h
    · left; have := L _ _ ha (by positivity) h
      rw [ex _ _ (by positivity) (by positivity), ex _ _ (by norm_num) hc0, ex _ _ (by positivity)
        (by positivity), ep, ep] at this; push_cast at this; linarith
    · right; have := L _ _ ha (by positivity) h
      rw [ex _ _ (by positivity) (by positivity), ex _ _ (by norm_num) hc0, ex _ _ (by positivity)
        hK0, ex _ _ hQ0 (by positivity), ep] at this; push_cast at this; linarith
  have g3 : ∀ a : ℝ, 0 < a → a ≤ c * (Q * H + H ^ 4 * K ^ 4) →
      Real.log a ≤ Real.log 2 + Real.log c + Real.log Q + Real.log H ∨
      Real.log a ≤ Real.log 2 + Real.log c + 4 * Real.log H + 4 * Real.log K := by
    intro a ha h
    rcases sum2 a _ _ (by positivity) (by positivity) h with h | h
    · left; have := L _ _ ha (by positivity) h
      rw [ex _ _ (by positivity) (by positivity), ex _ _ (by norm_num) hc0, ex _ _ hQ0 hH0] at this
      linarith
    · right; have := L _ _ ha (by positivity) h
      rw [ex _ _ (by positivity) (by positivity), ex _ _ (by norm_num) hc0, ex _ _ (by positivity)
        (by positivity), ep, ep] at this; push_cast at this; linarith
  have lT : Real.log (2 * (Q * H) ^ 2) = Real.log 2 + 2 * Real.log Q + 2 * Real.log H := by
    rw [ex _ _ (by norm_num) (by positivity), ep, ex _ _ hQ0 hH0]; push_cast; ring
  have f2 : (5 * Real.log H ≤ Real.log 2 + Real.log c + 3 * Real.log H + 3 * Real.log K ∨
      5 * Real.log H ≤ Real.log 2 + Real.log c + Real.log Q + 2 * Real.log H + Real.log K) ∨
      (Real.log 2 + 2 * Real.log Q + 2 * Real.log H ≤
        Real.log 2 + Real.log c + 3 * Real.log H + 3 * Real.log K ∨
      Real.log 2 + 2 * Real.log Q + 2 * Real.log H ≤
        Real.log 2 + Real.log c + Real.log Q + 2 * Real.log H + Real.log K) := by
    rcases e2 with h | h
    · left; have := g2 _ (by positivity) h; rw [ep] at this; push_cast at this; exact this
    · right; have := g2 _ (by positivity) h; rw [lT] at this; exact this
  have f3 : (5 * Real.log H ≤ Real.log 2 + Real.log c + Real.log Q + Real.log H ∨
      5 * Real.log H ≤ Real.log 2 + Real.log c + 4 * Real.log H + 4 * Real.log K) ∨
      (Real.log 2 + 2 * Real.log Q + 2 * Real.log H ≤
        Real.log 2 + Real.log c + Real.log Q + Real.log H ∨
      Real.log 2 + 2 * Real.log Q + 2 * Real.log H ≤
        Real.log 2 + Real.log c + 4 * Real.log H + 4 * Real.log K) := by
    rcases e3 with h | h
    · left; have := g3 _ (by positivity) h; rw [ep] at this; push_cast at this; exact this
    · right; have := g3 _ (by positivity) h; rw [lT] at this; exact this
  rcases f1 with a1 | a1 <;> rcases f2 with (a2 | a2) | (a2 | a2) <;>
    rcases f3 with (a3 | a3) | (a3 | a3) <;> linarith

/-! ### Real-size bounds for the three orders, in the monomials of `combine` -/

theorem size21 (Q H K B : ℤ) (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hB : B ≤ 7*Q*H) (hKQ : K ≤ 45*Q) :
    8*B*(H*K) + (H*K)^2 + 128 ≤ 2^17*(Q*H^2*K) := by
  have hm : 1 ≤ Q*H^2*K := by
    have := mul_le_mul hQ (one_le_pow₀ hH : (1:ℤ) ≤ H^2) zero_le_one (by omega)
    nlinarith only [this, hK]
  have hHK : 0 ≤ H*K := by positivity
  have a1 : 8*B*(H*K) ≤ 56*(Q*H^2*K) := by
    have := mul_le_mul_of_nonneg_right hB hHK
    nlinarith only [this]
  have a2 : (H*K)^2 ≤ 45*(Q*H^2*K) := by
    have := mul_le_mul_of_nonneg_left hKQ (show 0 ≤ H^2*K by positivity)
    nlinarith only [this]
  linarith only [a1, a2, hm]

theorem size31 (Q H K B : ℤ) (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hB : B ≤ 7*Q*H) :
    5000*(H*K)^3 + 320*B*(H*K) ≤ 2^17*(H^3*K^3 + Q*H^2*K) := by
  have hHK : 0 ≤ H*K := by positivity
  have a1 : 320*B*(H*K) ≤ 2240*(Q*H^2*K) := by
    have := mul_le_mul_of_nonneg_right hB hHK
    nlinarith only [this]
  have a0 : 0 ≤ Q*H^2*K := by positivity
  have a3 : 0 ≤ H^3*K^3 := by positivity
  nlinarith only [a1, a0, a3]

theorem size40 (Q H K B : ℤ) (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hB : B ≤ 7*Q*H) :
    16384*B + 5000*(H*K)^4 ≤ 2^17*(Q*H + H^4*K^4) := by
  have a0 : 0 ≤ Q*H := by positivity
  have a3 : 0 ≤ H^4*K^4 := by positivity
  nlinarith only [hB, a0, a3]

/-! ### The end-scale bound -/

/-- **`H^7 ≤ 2^360 Q² K^7`** from the three Padé orders, for dyadic `Q = 2^u`, `H = 2^a`. -/
theorem scale_ratio (u a : ℕ) (A j K : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hKQ : K ≤ 45*(2:ℤ)^u) :
    ((2:ℤ)^a)^7 ≤ 2^360 * ((2:ℤ)^u)^2 * K^7 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  rw [← hQd] at hD hK hKQ ⊢
  rw [← hHd] at hK ⊢
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  have hK7 : 1 ≤ K^7 := one_le_pow₀ hK1
  have hQ2 : 1 ≤ Q^2 := one_le_pow₀ hQ1
  have h360 : (1:ℤ) ≤ 2^360 := one_le_pow₀ (by norm_num)
  have hbig : (1:ℤ) ≤ 2^360 * Q^2 := by nlinarith only [hQ2, h360]
  have hHQ : H ≤ 2*Q := by
    rw [hHd, hQd, show (2:ℤ)*2^u = 2^(u+1) by ring]; exact pow_le_pow_right₀ (by norm_num) hau
  -- `j = 0`: `K = 9HD ≥ 9H`
  rcases (show j = 0 ∨ 1 ≤ j by omega) with hj | hj1
  · subst hj
    have hHK : H ≤ K := by nlinarith only [hK, hD, hH1]
    have := pow_le_pow_left₀ (by omega) hHK 7
    nlinarith only [this, hbig, hK7]
  -- small `H`
  rcases (show H < 288 ∨ 288 ≤ H by omega) with hs | hs
  · have h7 : H^7 ≤ 288^7 := pow_le_pow_left₀ (by omega) hs.le 7
    have : (288:ℤ)^7 ≤ 2^360 := by norm_num
    nlinarith only [h7, this, hbig, hK7, hQ2]
  -- the main case
  obtain ⟨B, hB⟩ : ∃ B, B = 3*H*A + j := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = H*K := ⟨_, rfl⟩
  have hx : X = 18*(Q*H)^2 + j^2 - B^2 := by rw [hX, hB, hK]; ring
  have hA2 : 2*A < 3*Q := by nlinarith only [hD, hA0, hQ1]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hjB : j ≤ B := by rw [hB]; nlinarith only [hA0, hH1]
  have hB7 : B ≤ 7*Q*H := by
    have : 2*B < 13*Q*H := by
      rw [hB]; nlinarith only [mul_lt_mul_of_pos_left hA2 (show 0 < 3*H by omega), hj2,
        mul_le_mul hQ1 hH1 zero_le_one (by omega)]
    have : 0 ≤ Q*H := by positivity
    linarith
  have hX0 : 288 ≤ X := by rw [hX]; nlinarith only [hs, hK1]
  have hXp : 0 < X := by omega
  have hj4 : j^2 ≤ 4 := by nlinarith only [hj1, hj2]
  have hT : Q*H = 2^(u+a) := by rw [hQd, hHd, pow_add]
  -- lower bounds `min(H^N, 2T²) ≤ value`
  have l21 := dyadic_lower a (u+a) 4 (value21 B j X) _ _ (positive21 B j X hB0 (by omega) hXp
    (by nlinarith only [hj4, hX0])) (by rw [identity21 A H (Q*H) j B X hB hx, hT, hHd])
  have l31 := dyadic_lower a (u+a) 5 (value31 B j X) _ _ (positive31 B j X hB0 (by omega) hXp
    (by nlinarith only [hj4, hX0])) (by rw [identity31 A H (Q*H) j B X hB hx, hT, hHd])
  have l40 := dyadic_lower a (u+a) 5 (value40 B j X) _ _ (positive40 B j X hjB (by omega) hXp)
    (by rw [identity40 A H (Q*H) j B X hB hx, hT, hHd])
  rw [← hHd, ← hT] at l21 l31 l40
  have u21 : value21 B j X ≤ 2^17*(Q*H^2*K) := (upper21 B j X hB0 (by omega) hj2 hXp (by nlinarith only [hj4, hX0])).trans
    (by rw [hX]; exact size21 Q H K B hQ1 hH1 hK1 hB7 hKQ)
  have u31 : value31 B j X ≤ 2^17*(H^3*K^3 + Q*H^2*K) := (upper31 B j X hB0 (by omega) hj2 hXp).trans
    (by rw [hX]; exact size31 Q H K B hQ1 hH1 hK1 hB7)
  have u40 : value40 B j X ≤ 2^17*(Q*H + H^4*K^4) := (upper40 B j X hB0 (by omega) hj2 hXp).trans
    (by rw [hX]; exact size40 Q H K B hQ1 hH1 hK1 hB7)
  -- to the reals
  have e1 : (H:ℝ)^4 ≤ (2^17:ℝ)*(Q*H^2*K) ∨ 2*((Q:ℝ)*H)^2 ≤ (2^17:ℝ)*(Q*H^2*K) := by
    rcases l21 with h | h
    · left; exact_mod_cast h.trans u21
    · right; exact_mod_cast h.trans u21
  have e2 : (H:ℝ)^5 ≤ (2^17:ℝ)*(H^3*K^3 + Q*H^2*K) ∨
      2*((Q:ℝ)*H)^2 ≤ (2^17:ℝ)*(H^3*K^3 + Q*H^2*K) := by
    rcases l31 with h | h
    · left; exact_mod_cast h.trans u31
    · right; exact_mod_cast h.trans u31
  have e3 : (H:ℝ)^5 ≤ (2^17:ℝ)*(Q*H + H^4*K^4) ∨ 2*((Q:ℝ)*H)^2 ≤ (2^17:ℝ)*(Q*H + H^4*K^4) := by
    rcases l40 with h | h
    · left; exact_mod_cast h.trans u40
    · right; exact_mod_cast h.trans u40
  have hc := combine (H:ℝ) Q K (2^17) (by exact_mod_cast hH1) (by exact_mod_cast hQ1)
    (by exact_mod_cast hK1) (by norm_num) (by exact_mod_cast hHQ) e1 e2 e3
  have : ((2:ℝ) * 2^17)^20 = 2^360 := by norm_num
  rw [this] at hc
  exact_mod_cast hc

/-- **The `16/7` end scale**: with `K · V < 45 Q² H` and `V ≥ QH`, `V^7 < 2^399 Q^16`. -/
theorem end_scale_sixteen (u a : ℕ) (A j K V : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hVge : (2:ℤ)^u * 2^a ≤ V) (hKV : K * V < 45 * ((2:ℤ)^u)^2 * 2^a) :
    V^7 < 2^399 * ((2:ℤ)^u)^16 := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  rw [← hQd, ← hHd] at hVge hKV
  have hKQ : K ≤ 45*Q := by
    have h1 := mul_le_mul_of_nonneg_left hVge (show 0 ≤ K by omega)
    have h2 : K*(Q*H) < (45*Q)*(Q*H) := by nlinarith only [h1, hKV]
    exact (lt_of_mul_lt_mul_right h2 (by positivity)).le
  have hr := scale_ratio u a A j K hau hA0 hj0 hj2 hD hK hK1 (by rw [← hQd]; exact hKQ)
  rw [← hQd, ← hHd] at hr
  rw [← hQd]
  have hV0 : 0 ≤ V := le_trans (by positivity) hVge
  have h7 : (K*V)^7 < (45*Q^2*H)^7 := pow_lt_pow_left₀ hKV (by positivity) (by norm_num)
  have h8 : (45*Q^2*H)^7 ≤ 45^7*Q^14 * (2^360*Q^2*K^7) := by
    have : (45*Q^2*H)^7 = 45^7*Q^14*H^7 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hK7 : 0 < K^7 := by positivity
  have h9 : K^7 * V^7 < K^7 * (2^399 * Q^16) := by
    have e : (45:ℤ)^7*Q^14*(2^360*Q^2*K^7) ≤ K^7*(2^399*Q^16) := by
      have : (45:ℤ)^7 ≤ 2^39 := by norm_num
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2^360*Q^16*K^7 by positivity)
      nlinarith only [this]
    nlinarith only [h7, h8, e]
  exact lt_of_mul_lt_mul_left h9 hK7.le

#print axioms end_scale_sixteen

end NormalNumbers.SqrtTwoRoutes.PairPadeNorm
