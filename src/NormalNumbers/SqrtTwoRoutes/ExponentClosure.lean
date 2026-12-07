/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SwitchBlock

/-!
# The sharp pair window from effective dyadic exponents with product at most 2

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

A failure of the sharp pair window at `u = N + 1` with switch offset `e` (`SwitchBlock`) forces
two dyadic approximations to √2: `b / 2^u` with exponent `κ₁ = 2 - θ` and a fraction with
denominator `3 · 2^(2u - e)` with exponent `κ₃ = 2 / (2 - θ)`, where `θ = e / u`, so `κ₁ κ₃ = 2`
for every `θ`.  `DyadicExponent s K λ` is the unit-normalized strict effective lower bound
`2^(-λ u) < |√2 - p / (s 2^u)|` for `u ≥ K` (the shape of `SwitchBlock.BauerBennett`, which is
the case `λ = 293/200`).

* `general_band`: under `DyadicExponent 1 K₁ λ₁` and `DyadicExponent 3 K₃ λ₃`, a failure has
  `(2 - λ₁) u < e` and `λ₃ e < 2 (λ₃ - 1) u`.
* `band_empty`: those two are incompatible once `λ₁ λ₃ ≤ 2`, so `sharp_pair_of_exponents` gives
  a hit in `[N, 2N + 2)` for every `N ≥ max K - 1` (and `N ≥ 2`).  Equality is allowed, for this
  strict unit-normalized hypothesis; a bound with a multiplicative constant below one is weaker.
* `band_empty_iff`: with `λ₁ = λ₃ = λ` the band is empty iff `λ² ≤ 2`, so the reduction is
  tight; for `λ > √2` it contains the critical shape `θ* = 2 - √2`.
* `bauerBennett_not_closing`: the published `λ = 293/200` has `λ² > 2`.

Weight: a reduction of the sharp pair to one named Diophantine target (an effective exponent
`≤ √2`, or product `≤ 2`, for √2 at denominators `2^k` and `3 · 2^k`), beyond the published
1.465.  No new Diophantine input; the target is open.

Positive control (`PadeControl.lean`): for `ξ = √(4^14 + 1)` the explicit Bennett–Bugeaud 2012
Padé exponent `1 + log₂ 48 / 14 < 7/5` gives a pair window below `2N` (`ξ/3` or `ξ`), so the
`2N` barrier here is the size of `√2`'s exponent, not the pair mechanism.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExponentClosure
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open MultiImageRigidity TriplePin RigidRatio SwitchBlock

/-- An effective strict dyadic exponent `λ` for √2 at denominators `s · 2^u`, `u ≥ K`. -/
def DyadicExponent (s K : ℕ) (l : ℝ) : Prop := ∀ (u : ℕ), K ≤ u → ∀ p : ℤ,
  (2:ℝ)^(-l*u) < |Real.sqrt 2 - (p:ℝ)/((s:ℝ)*2^u)|

/-- `BauerBennett` is the exponent `293/200`. -/
theorem bauerBennett_iff (s K : ℕ) : BauerBennett s K ↔ DyadicExponent s K (293/200) := Iff.rfl

theorem exp_scaled {s K u : ℕ} {l : ℝ} (hs : 1 ≤ s) (hK : K ≤ u)
    (lit : DyadicExponent s K l) (p : ℤ) :
    (2:ℝ)^(-(l-1)*u) ≤ |((s:ℝ)*Real.sqrt 2)*2^u-p| := by
  let q := (2:ℝ)^u
  have hq : 0 < q := by dsimp [q]; positivity
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hp : 0 < (s:ℝ)*q := mul_pos (lt_of_lt_of_le zero_lt_one hsr) hq
  have h := lit u hK p
  change _ < |Real.sqrt 2 - (p:ℝ)/((s:ℝ)*q)| at h
  have prod := mul_lt_mul_of_pos_right h hq
  have cmp : q ≤ (s:ℝ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr hsr) hq.le]
  have inc := mul_le_mul_of_nonneg_left cmp (abs_nonneg (Real.sqrt 2-(p:ℝ)/((s:ℝ)*q)))
  have eq : ((s:ℝ)*Real.sqrt 2)*q-p = (Real.sqrt 2 - p/((s:ℝ)*q))*((s:ℝ)*q) := by
    field_simp
  have pw : (2:ℝ)^(-l*u)*q = (2:ℝ)^(-(l-1)*u) := by
    dsimp [q]
    rw [← Real.rpow_natCast 2 u, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  change _ ≤ |((s:ℝ)*Real.sqrt 2)*q-p|
  rw [eq,abs_mul,abs_of_pos hp,← pw]
  exact prod.le.trans inc

/-- **The band for general exponents.**  Past both thresholds a failure has
`(2 - λ₁) u < e` and `λ₃ e < 2 (λ₃ - 1) u`. -/
theorem general_band {K₁ K₃ N : ℕ} {l1 l3 : ℝ}
    (L₁ : DyadicExponent 1 K₁ l1) (L₃ : DyadicExponent 3 K₃ l3)
    (hK₁ : K₁ ≤ N+1) (hK₃ : K₃ ≤ N+1) (hN : 2 ≤ N)
    (avoid : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k) :
    let u := N+1
    ∃ e < u, ∃ b : ℤ, b^2+offset e=2*((2:ℤ)^u)^2 ∧
      (2-l1)*(u:ℝ) < e ∧ l3*(e:ℝ) < 2*(l3-1)*u := by
  let u := N+1
  obtain ⟨e,he,b,eq,hw⟩ := failed_witness hN avoid
  change ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = (2:ℤ)^u*(3*b)+2^e at hw
  have split : (2:ℤ)^u = 2^e*2^(u-e) := by rw [← pow_add, Nat.add_sub_of_le (by omega : e ≤ u)]
  let w := (2:ℤ)^(u-e)*(3*b)+1
  have fe : ⌊(3*Real.sqrt 2)*2^(2*u)⌋ = 2^e*w := by dsimp [w]; rw [hw,split]; ring
  have he2 : e ≤ 2*u := by dsimp [u]; omega
  have L := exp_scaled (by decide : 1 ≤ 3) (show K₃ ≤ 2*u-e by dsimp [u]; omega) L₃ w
  have tail := tail_bound (τ := 2-l3) (A := 0) (by convert L using 1 <;> push_cast <;> ring_nf)
    he2 fe
  rw [Nat.cast_sub he2] at tail
  push_cast at tail
  have upper : l3*(e:ℝ) < 2*(l3-1)*u := by linarith only [tail]

  let q := (2:ℝ)^u
  let d := Real.sqrt 2*q-b
  have hq : 0 < q := by dsimp [q]; positivity
  have hlow := Int.floor_le ((3*Real.sqrt 2)*2^(2*u))
  have hhigh := Int.lt_floor_add_one ((3*Real.sqrt 2)*2^(2*u))
  rw [hw] at hlow hhigh
  push_cast at hlow hhigh
  have qp : (2:ℝ)^(2*u)=q*q := by rw [two_mul,pow_add]
  rw [qp] at hlow hhigh
  change q*(3*b)+(2:ℝ)^e ≤ _ at hlow
  change _ < q*(3*b)+(2:ℝ)^e+1 at hhigh
  have a : (2:ℝ)^e ≤ 3*q*d := by dsimp [d]; linarith only [hlow]
  have bnd : 3*q*d < (2:ℝ)^e+1 := by dsimp [d]; linarith only [hhigh]
  have es : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have pos : 0 ≤ d := by
    by_contra! neg
    nlinarith only [a,es,mul_neg_of_pos_of_neg hq neg]
  have LL := exp_scaled (by decide : 1 ≤ 1) hK₁ L₁ b
  have val : (2:ℝ)^(-(l1-1)*u) ≤ d := by
    simp only [Nat.cast_one,one_mul] at LL
    change (2:ℝ)^(-(l1-1)*u) ≤ |d| at LL
    rwa [abs_of_nonneg pos] at LL
  have power : (2:ℝ)^(-(l1-1)*u)*q = (2:ℝ)^((2-l1)*u) := by
    dsimp [q]
    rw [← Real.rpow_natCast 2 u, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have tmp := mul_le_mul_of_nonneg_right val hq.le
  rw [power] at tmp
  have pp : (2:ℝ)^((2-l1)*u) < (2:ℝ)^e := by linarith only [tmp,bnd,es]
  rw [← Real.rpow_natCast 2 e,Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)] at pp
  exact ⟨e,he,b,eq,pp,upper⟩

/-- The two band inequalities are incompatible once `λ₁ λ₃ ≤ 2`. -/
theorem band_empty {l1 l3 u e : ℝ} (h3 : 0 < l3) (hu : 0 ≤ u)
    (lo : (2 - l1) * u < e) (hi : l3 * e < 2 * (l3 - 1) * u) (hp : l1 * l3 ≤ 2) : False := by
  nlinarith [mul_lt_mul_of_pos_left lo h3, mul_nonneg (sub_nonneg.2 hp) hu]

/-- **Sharp pair window from exponents with product at most 2.** -/
theorem sharp_pair_of_exponents {K₁ K₃ N : ℕ} {l1 l3 : ℝ}
    (L₁ : DyadicExponent 1 K₁ l1) (L₃ : DyadicExponent 3 K₃ l3)
    (hl3 : 0 < l3) (hp : l1 * l3 ≤ 2)
    (hK₁ : K₁ ≤ N+1) (hK₃ : K₃ ≤ N+1) (hN : 2 ≤ N) :
    ∃ k, N ≤ k ∧ k < 2*N+2 ∧ pairAt k := by
  by_contra h
  have avoid : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k := fun k h1 h2 hk => h ⟨k, h1, h2, hk⟩
  obtain ⟨e, _, _, _, lo, hi⟩ := general_band L₁ L₃ hK₁ hK₃ hN avoid
  exact band_empty hl3 (by positivity) lo hi hp

/-- For `λ > √2` the band is nonempty (tightness of the reduction). -/
theorem band_nonempty {l : ℝ} (hl : 0 < l) (h : 2 < l^2) :
    ∃ θ : ℝ, 2 - l < θ ∧ l * θ < 2 * (l - 1) := by
  have key : 2 - l < 2*(l-1)/l := by rw [lt_div_iff₀ hl]; nlinarith
  refine ⟨(2 - l + 2*(l-1)/l)/2, by linarith, ?_⟩
  have e1 : l * ((2 - l + 2*(l-1)/l)/2) = (l*(2-l) + 2*(l-1))/2 := by
    field_simp
  rw [e1]
  nlinarith

/-- With equal exponents the band is empty iff `λ² ≤ 2`. -/
theorem band_empty_iff {l : ℝ} (hl : 0 < l) :
    (∀ θ : ℝ, ¬(2 - l < θ ∧ l * θ < 2 * (l - 1))) ↔ l^2 ≤ 2 := by
  constructor
  · intro H
    by_contra hc
    push Not at hc
    obtain ⟨θ, h1, h2⟩ := band_nonempty hl hc
    exact H θ ⟨h1, h2⟩
  · rintro hp θ ⟨h1, h2⟩
    exact band_empty (l1 := l) (l3 := l) (u := 1) (e := θ) hl zero_le_one (by linarith) (by linarith) (by nlinarith)

/-- Control: over all denominators √2 has exponent 2 (Dirichlet), so an exponent below 2 is a
statement about the dyadic denominators `s · 2^u` only.  A fixed-base hypergeometric Padé family
gives exponent `→ 2` for √2 (`experiments/hypergeometric_dyadic_exponent.py`), as for any
quadratic; the dyadic gain needs a point small in both valuations. -/
theorem all_denominators_exponent_two :
    {q : ℚ | |Real.sqrt 2 - q| < 1 / (q.den : ℝ)^2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two

/-- The published Bauer–Bennett exponent does not close the band. -/
theorem bauerBennett_not_closing : 2 < ((293:ℝ)/200)^2 := by norm_num

end NormalNumbers.SqrtTwoRoutes.ExponentClosure
