/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageCompatibility

/-!
# Resultant isolation between integer quadratics, and the splice at independent scales

Read `FourStageCompatibility.lean`.  Its `isolated` is the near-root rigidity lemma for one
comparison polynomial `Z² − 4QZ + 4` at the aligned scales `S = Q`, `T = U = Q²`.  This file proves
the generic form and applies it at arbitrary independent scales.  The method bounds the
resultant in the independent variables and splits by their relative sizes.

* `res`, `cofactor`, `res_eq`: for integer quadratics `G = αZ² + βZ + γ` and `P = aZ² + bZ + c` with
  `P(z) = 0`, the integer resultant equals `G(z) W` with `W = α(b+az)² − βa(b+az) + γa²`
  (that is, `a² G(z')` at the other root `z'`).
* `cofactor_le`: `|W| ≤ (4|α| + 2|β| + |γ|) H²` when `|z| ≤ 1` and `|a|, |b| ≤ H`.
* **`isolation`**: if `z` is irrational and `|G(z)| (4|α| + 2|β| + |γ|) H² < 1`, then `G(z) = 0`.
  The case `W = 0` is settled by the linear relation between the two polynomials.
* `Gs`, `splice_eval`: the first-two-term comparison polynomial `S²Z² − 4STZ + 4T` of the normalized
  splice `y = (1 + 1/(4T) + 1/(768TU))/S` takes the value `1/(2T) − 1/(192U) + e² + 1/(384TU)`,
  where `e = 1/(4T) + 1/(768TU)`.
* `odd_factor`, `delta_ab` (`delta_ab_teeth`): at dyadic `T = 2^t`, `U = 2^u` the ratio
  `96U/T = 3·2^k` is never `1`, so with `a = 1/(2T)`, `b = 1/(192U)` the splice value
  `a − b + a²(1+b)²/4 + ab` lies between `max(a, b)/8` and `4 max(a, b)` in absolute value.
* **`splice_excludes`**: for `S ≥ 1` and any common divisor `g` of `S², 4ST, 4T`, if
  `2 |Gs(w)| (4S² + 8ST + 4T) H² ≤ g²` with `|w| ≤ 1`, then every irrational quadratic root `z` with
  `|z| ≤ 1` and `|a|, |b| ≤ H` has `|Gs(w)| ≤ (2S² + 4ST)|z − w|`.  This includes the comparison
  root itself (the case `Gs(z) = 0`).
* **`dyadic_excludes`**: at `S = 2^s` (`s ≥ 1`), `T = 2^t`, `U = 2^u`, with
  `m = max(1/(2T), 1/(192U))`, if `8 m (4S² + 8ST + 4T) H² ≤ g²` then every such `z` has
  `m ≤ 8 (2S² + 4ST) |z − y|`.

**Weight.**  A route obstruction at independent dwells: below the height threshold
`H² ≍ g² / (m · max(S², ST))` no quadratic tracks the three-term splice better than
`m / max(S², ST)`, whatever the relative sizes of `S, T, U`.  Here `4S² + 8ST + 4T` is comparable to
`S max(S, T)` and `m⁻¹` to `min(T, 96U)`.  In regime `S² ≤ 4T` (`g = S²`, so `S ≤ 2T`) the threshold
is `H² ≍ S³ min(T, 96U)/T`; for `S² > 4T` (`g = 4T`) it is `H² ≍ T² min(T, 96U)/(S max(S, T))`,
which keeps the factor `T/S` when `S < T < S²/4`.
Above the threshold the lemma is silent: failing this sufficient test says nothing about actual
proximity.  It does not bound the `{1, 31, 33}` coefficient by
itself; the upper `7` is `FourStageSeven.uniform_seven`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ResultantIsolation

/-- The resultant of `αZ² + βZ + γ` and `aZ² + bZ + c`. -/
def res (al be ga a b c : ℤ) : ℤ := (a*ga-c*al)^2-(a*be-b*al)*(b*ga-c*be)

/-- `a² G(z')` at the other root `z' = −(b + az)/a` of `P`. -/
def cofactor (al be ga a b : ℝ) (z : ℝ) : ℝ := al*(b+a*z)^2-be*a*(b+a*z)+ga*a^2

theorem res_eq {al be ga a b c : ℤ} {z : ℝ} (root : (a:ℝ)*z^2+b*z+c=0) :
    (res al be ga a b c : ℝ) = ((al:ℝ)*z^2+be*z+ga)*cofactor al be ga a b z := by
  unfold res cofactor; push_cast
  linear_combination (-(a:ℝ)*al^2*z^2-2*a*al*ga+a*be^2-al^2*b*z+al^2*c-al*b*be)*root

theorem cofactor_le {al be ga a b : ℝ} {z H : ℝ} (hz : |z|≤1) (ha : |a|≤H) (hb : |b|≤H) :
    |cofactor al be ga a b z| ≤ (4*|al|+2*|be|+|ga|)*H^2 := by
  have h0 : 0≤H := (abs_nonneg a).trans ha
  have u : |b+a*z|≤2*H := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul ha hz (abs_nonneg z) h0]
  have u2 : |b+a*z|^2≤4*H^2 := by nlinarith [abs_nonneg (b+a*z)]
  unfold cofactor
  have t1 : |al*(b+a*z)^2| ≤ |al| *(4*H^2) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left u2 (abs_nonneg _)
  have t2 : |be*a*(b+a*z)| ≤ |be| *(2*H^2) := by
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [mul_le_mul ha u (abs_nonneg _) h0]
  have t3 : |ga*a^2| ≤ |ga| *H^2 := by
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [abs_nonneg a]
  calc |al*(b+a*z)^2-be*a*(b+a*z)+ga*a^2|
      ≤ |al*(b+a*z)^2| + |be*a*(b+a*z)| + |ga*a^2| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by nlinarith [t1, t2, t3]

/-- **Resultant isolation.**  An irrational quadratic root at which an integer quadratic `G` is
smaller than `1/((4|α| + 2|β| + |γ|) H²)` is a root of `G`. -/
theorem isolation {al be ga a b c : ℤ} {z H : ℝ} (an : a≠0) (irr : Irrational z) (hz : |z|≤1)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (root : (a:ℝ)*z^2+b*z+c=0)
    (close : |(al:ℝ)*z^2+be*z+ga| *((4*|(al:ℝ)|+2*|(be:ℝ)|+|(ga:ℝ)|)*H^2) < 1) :
    (al:ℝ)*z^2+be*z+ga=0 := by
  have idn := res_eq (al:=al) (be:=be) (ga:=ga) root
  have small : |(res al be ga a b c : ℝ)| < 1 := by
    rw [idn, abs_mul]
    exact (mul_le_mul_of_nonneg_left (cofactor_le hz ha hb) (abs_nonneg _)).trans_lt close
  have rz : res al be ga a b c = 0 := by
    have : |res al be ga a b c| < 1 := by exact_mod_cast small
    have := abs_lt.mp this; omega
  by_contra gn
  have wz : cofactor al be ga a b z = 0 := by
    have : ((al:ℝ)*z^2+be*z+ga)*cofactor al be ga a b z = 0 := by rw [← idn, rz]; simp
    exact (mul_eq_zero.mp this).resolve_left gn
  have aR : (a:ℝ)≠0 := by exact_mod_cast an
  -- the linear relation `(b + az)(aβ − αb) = a(aγ − αc)`
  have lin : ((b:ℝ)+a*z)*(a*be-al*b) = a*(a*ga-al*c) := by
    have : (a:ℝ)*(((b:ℝ)+a*z)*(a*be-al*b) - a*(a*ga-al*c)) = 0 := by
      unfold cofactor at wz
      linear_combination (-(a:ℝ))*wz+((al:ℝ)*a^2)*root
    have := (mul_eq_zero.mp this).resolve_left aR
    linarith
  have d1 : a*be-al*b = 0 := by
    by_contra d
    apply irr
    have dR : ((a*be-al*b : ℤ):ℝ)≠0 := by exact_mod_cast d
    push_cast at dR
    have hz' : z = ((a:ℝ)*(a*ga-al*c)/(a*be-al*b)-b)/a := by
      rw [eq_div_iff aR, eq_sub_iff_add_eq, eq_div_iff dR]; linear_combination lin
    exact ⟨((a:ℚ)*(a*ga-al*c)/(a*be-al*b)-b)/a, by push_cast; rw [hz']⟩
  have d1R : (a:ℝ)*be-al*b = 0 := by exact_mod_cast d1
  have d2R : (a:ℝ)*ga-al*c = 0 := by
    rw [d1R, mul_zero] at lin
    exact ((mul_eq_zero.mp lin.symm).resolve_left aR)
  apply gn
  have : (a:ℝ)*((al:ℝ)*z^2+be*z+ga) = 0 := by
    linear_combination (al:ℝ)*root+z*d1R+d2R
  exact (mul_eq_zero.mp this).resolve_left aR

/-- The first-two-term comparison polynomial of the normalized splice. -/
def Gs (S T z : ℝ) : ℝ := S^2*z^2-4*S*T*z+4*T

/-- The normalized splice `124 r` of `FourStageCompatibility.splice_formula`. -/
noncomputable def y (S T U : ℝ) : ℝ := (1+1/(4*T)+1/(768*T*U))/S

theorem splice_eval {S T U : ℝ} (hS : S≠0) (hT : T≠0) (hU : U≠0) :
    Gs S T (y S T U) = 1/(2*T)-1/(192*U)+(1/(4*T)+1/(768*T*U))^2+1/(384*T*U) := by
  unfold Gs y; field_simp; ring

theorem gs_lip (S T z w : ℝ) : Gs S T w - Gs S T z = (w-z)*(S^2*(w+z)-4*S*T) := by
  unfold Gs; ring

/-- **Splice exclusion at independent scales.** -/
theorem splice_excludes {S T g : ℕ} {al be ga a b c : ℤ} {z w H : ℝ}
    (hS : 0<S) (hg : 0<g) (hal : (g:ℤ)*al = (S:ℤ)^2) (hbe : (g:ℤ)*be = -(4*S*T))
    (hga : (g:ℤ)*ga = 4*T)
    (an : a≠0) (irr : Irrational z) (hz : |z|≤1) (hw : |w|≤1)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (root : (a:ℝ)*z^2+b*z+c=0)
    (thr : 2*|Gs S T w| *(4*(S:ℝ)^2+8*S*T+4*T)*H^2 ≤ (g:ℝ)^2) :
    |Gs S T w| ≤ (2*(S:ℝ)^2+4*S*T)*|z-w| := by
  have gR : (0:ℝ)<g := by exact_mod_cast hg
  have alR : (g:ℝ)*al = (S:ℝ)^2 := by exact_mod_cast hal
  have beR : (g:ℝ)*be = -(4*S*T) := by exact_mod_cast hbe
  have gaR : (g:ℝ)*ga = 4*T := by exact_mod_cast hga
  have S0 : (0:ℝ)≤S := Nat.cast_nonneg S
  have T0 : (0:ℝ)≤T := Nat.cast_nonneg T
  have lip : |Gs S T w - Gs S T z| ≤ (2*(S:ℝ)^2+4*S*T)*|z-w| := by
    rw [gs_lip, abs_mul, abs_sub_comm w z, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    have wz : |w+z| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ)≤S^2),
      abs_of_nonneg (by positivity : (0:ℝ)≤4*S*T)]
    nlinarith [mul_le_mul_of_nonneg_left wz (by positivity : (0:ℝ)≤(S:ℝ)^2)]
  -- `G = Gs / g` has integer coefficients `α, β, γ`
  have gdef : (al:ℝ)*z^2+be*z+ga = Gs S T z / g := by
    unfold Gs; field_simp; linear_combination z^2*alR+z*beR+gaR
  have coef : 4*|(al:ℝ)|+2*|(be:ℝ)|+|(ga:ℝ)| = (4*(S:ℝ)^2+8*S*T+4*T)/g := by
    have e1 : (al:ℝ) = S^2/g := by field_simp; linarith
    have e2 : (be:ℝ) = -(4*S*T)/g := by field_simp; linarith
    have e3 : (ga:ℝ) = 4*T/g := by field_simp; linarith
    rw [e1, e2, e3, abs_div, abs_div, abs_div, abs_neg, abs_of_pos gR,
      abs_of_nonneg (by positivity : (0:ℝ)≤S^2), abs_of_nonneg (by positivity : (0:ℝ)≤4*S*T),
      abs_of_nonneg (by positivity : (0:ℝ)≤4*T)]
    ring
  by_cases gz : Gs S T z = 0
  · rw [gz, sub_zero] at lip; exact lip
  · have far : 1 ≤ |(al:ℝ)*z^2+be*z+ga| *((4*|(al:ℝ)|+2*|(be:ℝ)|+|(ga:ℝ)|)*H^2) := by
      by_contra hc
      replace hc := not_le.mp hc
      exact gz (by
        have := isolation an irr hz ha hb root hc
        rw [gdef] at this
        exact (div_eq_zero_iff.mp this).resolve_right gR.ne')
    rw [gdef, coef, abs_div, abs_of_pos gR] at far
    have key : (g:ℝ)^2 ≤ |Gs S T z| *((4*(S:ℝ)^2+8*S*T+4*T)*H^2) := by
      have : |Gs S T z|/g*((4*(S:ℝ)^2+8*S*T+4*T)/g*H^2)
          = |Gs S T z| *((4*(S:ℝ)^2+8*S*T+4*T)*H^2)/g^2 := by field_simp
      rw [this, le_div_iff₀ (by positivity)] at far
      linarith
    -- `|Gs z| ≥ 2 |Gs w|`, so `|Gs w| ≤ |Gs w − Gs z|`
    have D0 : 0 < (4*(S:ℝ)^2+8*S*T+4*T)*H^2 := by
      have h1 : 1 ≤ |(a:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs an
      have hH : 0 < H := by linarith
      have s1 : (1:ℝ) ≤ S := by exact_mod_cast hS
      have : (0:ℝ) < 4*(S:ℝ)^2+8*S*T+4*T := by nlinarith [mul_nonneg S0 T0]
      exact mul_pos this (pow_pos hH 2)
    have two : 2*|Gs S T w| ≤ |Gs S T z| := by
      by_contra hc
      replace hc := not_le.mp hc
      have := mul_lt_mul_of_pos_right hc D0
      nlinarith [thr, key]
    have tri : |Gs S T z| ≤ |Gs S T w - Gs S T z| + |Gs S T w| := by
      have := abs_sub_abs_le_abs_sub (Gs S T z) (Gs S T w)
      rw [abs_sub_comm (Gs S T z)] at this; linarith
    linarith

/-- **The odd factor.**  `96U/T = 3·2^k` is never `1`, so `1/(2T)` and `1/(192U)` differ by a fixed
fraction of the larger: `b ≤ 2a/3` or `a ≤ 3b/4` for `a = 1/(2·2^t)`, `b = 1/(192·2^u)`. -/
theorem odd_factor (t u : ℕ) :
    1/(192*(2:ℝ)^u) ≤ (2/3)*(1/(2*(2:ℝ)^t)) ∨
      (1/(2*(2:ℝ)^t) ≤ (3/4)*(1/(192*(2:ℝ)^u)) ∧ 1/(2*(2:ℝ)^t) ≤ 1/256) := by
  have X0 : (0:ℝ) < 2^t := by positivity
  have Y1 : (1:ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
  rcases le_or_gt t (u+6) with h | h
  · left
    have hx : (2:ℝ)^t ≤ 64*2^u := by
      calc (2:ℝ)^t ≤ 2^(u+6) := pow_le_pow_right₀ (by norm_num) h
        _ = 64*2^u := by ring
    have e : (2/3)*(1/(2*(2:ℝ)^t)) = 1/(3*2^t) := by field_simp
    rw [e]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · right
    have hx : 128*(2:ℝ)^u ≤ 2^t := by
      calc 128*(2:ℝ)^u = 2^(u+7) := by ring
        _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (3/4)*(1/(192*(2:ℝ)^u)) = 1/(256*2^u) := by field_simp; ring
    rw [e]
    exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
      one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

/-- The splice value `a − b + a²(1+b)²/4 + ab` is within a factor `8` of `max a b`. -/
theorem delta_ab {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ 1/2) (b1 : b ≤ 1/192)
    (hc : b ≤ (2/3)*a ∨ (a ≤ (3/4)*b ∧ a ≤ 1/256)) :
    max a b ≤ 8*|a-b+a^2*(1+b)^2/4+a*b| ∧ |a-b+a^2*(1+b)^2/4+a*b| ≤ 4*max a b := by
  have eps0 : 0 ≤ a^2*(1+b)^2/4+a*b := by positivity
  have eps1 : a^2*(1+b)^2/4+a*b ≤ (3/2)*a := by
    have : (1+b)^2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
  have ma := le_max_left a b
  have mb := le_max_right a b
  refine ⟨?_, ?_⟩
  · rcases hc with h | ⟨h, h'⟩
    · have pos : 0 ≤ a-b+a^2*(1+b)^2/4+a*b := by linarith
      rw [abs_of_nonneg pos, max_eq_left (by linarith)]; linarith
    · have small : a^2*(1+b)^2/4+a*b ≤ b/8 := by
        have : (1+b)^2 ≤ 4 := by nlinarith
        have t1 : a^2*(1+b)^2/4 ≤ a^2 := by nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
        nlinarith [mul_le_mul_of_nonneg_left h' a0, mul_le_mul_of_nonneg_left b1 a0]
      have neg : a-b+a^2*(1+b)^2/4+a*b ≤ -(b/8) := by linarith
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; linarith
  · refine (abs_le.mpr ⟨?_, ?_⟩).trans le_rfl <;> linarith

/-- Teeth for `delta_ab`: without the odd factor (`b = a`, i.e. the non-dyadic resonance
`U = T/96`) the leading terms cancel and the lower bound fails. -/
theorem delta_ab_teeth :
    ¬ (max (1/192:ℝ) (1/192) ≤ 8*|1/192-1/192+(1/192:ℝ)^2*(1+1/192)^2/4+1/192*(1/192)|) := by
  norm_num [abs_of_pos]

/-- **Dyadic splice exclusion.**  At `S = 2^s` (`s ≥ 1`), `T = 2^t`, `U = 2^u`, for any common
divisor `g` of `S², 4ST, 4T`. -/
theorem dyadic_excludes {s t u g : ℕ} {al be ga a b c : ℤ} {z H : ℝ} (hs : 1 ≤ s) (hg : 0<g)
    (hal : (g:ℤ)*al = ((2^s:ℕ):ℤ)^2) (hbe : (g:ℤ)*be = -(4*(2^s:ℕ)*(2^t:ℕ)))
    (hga : (g:ℤ)*ga = 4*(2^t:ℕ))
    (an : a≠0) (irr : Irrational z) (hz : |z|≤1)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (root : (a:ℝ)*z^2+b*z+c=0)
    (thr : 8*max (1/(2*(2:ℝ)^t)) (1/(192*(2:ℝ)^u))
        *(4*((2:ℝ)^s)^2+8*2^s*2^t+4*2^t)*H^2 ≤ (g:ℝ)^2) :
    max (1/(2*(2:ℝ)^t)) (1/(192*(2:ℝ)^u))
      ≤ 8*((2*((2:ℝ)^s)^2+4*2^s*2^t)*|z-y (2^s) (2^t) (2^u)|) := by
  set A := 1/(2*(2:ℝ)^t) with hA
  set B := 1/(192*(2:ℝ)^u) with hB
  have X1 : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have Y1 : (1:ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have S2 : (2:ℝ) ≤ 2^s := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have A1 : A ≤ 1/2 := by
    rw [hA]; exact one_div_le_one_div_of_le (by norm_num) (by linarith : (2:ℝ) ≤ 2*2^t)
  have B1 : B ≤ 1/192 := by
    rw [hB]; exact one_div_le_one_div_of_le (by norm_num) (by linarith : (192:ℝ) ≤ 192*2^u)
  have val : Gs (2^s) (2^t) (y (2^s) (2^t) (2^u)) = A-B+A^2*(1+B)^2/4+A*B := by
    rw [splice_eval (by positivity) (by positivity) (by positivity), hA, hB]
    field_simp; ring
  obtain ⟨lo, hi⟩ := delta_ab A0 B0 A1 B1 (odd_factor t u)
  have yb : |y (2^s) (2^t) (2^u)| ≤ 1 := by
    unfold y
    have n0 : 0 ≤ 1+1/(4*(2:ℝ)^t)+1/(768*2^t*2^u) := by positivity
    have n2 : 1+1/(4*(2:ℝ)^t)+1/(768*2^t*2^u) ≤ 2 := by
      have : 1/(4*(2:ℝ)^t) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have : 1/(768*(2:ℝ)^t*2^u) ≤ 1/768 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have key := splice_excludes (S:=2^s) (T:=2^t) (w:=y (2^s) (2^t) (2^u)) (by positivity) hg
    hal hbe hga an irr hz yb ha hb root (by
      push_cast; rw [val]
      calc 2*|A-B+A^2*(1+B)^2/4+A*B| *(4*((2:ℝ)^s)^2+8*2^s*2^t+4*2^t)*H^2
          ≤ 8*max A B*(4*((2:ℝ)^s)^2+8*2^s*2^t+4*2^t)*H^2 := by
            have h2 : 2*|A-B+A^2*(1+B)^2/4+A*B| ≤ 8*max A B := by linarith
            have hD : 0 ≤ (4*((2:ℝ)^s)^2+8*2^s*2^t+4*2^t)*H^2 := by positivity
            nlinarith [mul_le_mul_of_nonneg_right h2 hD]
        _ ≤ _ := thr)
  push_cast at key; rw [val] at key
  linarith

end NormalNumbers.SqrtTwoRoutes.ResultantIsolation
