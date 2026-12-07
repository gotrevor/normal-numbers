/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WalkExponent888

/-!
# Exponent 5 is attained: the (8,8,8) walk's height exponent is exactly 5

Read `WalkExponent888.lean` (the family is the `h = 4` Hermite–Padé anchor of
`exact_splice.best_forms`, contact `20`, derivative order `0`).

The anchor, cleared to integers at `Q = X₀^4 = 2^I`, is
`F_Q = a Z² + (b₀ Q + b₁) Z + (c₀ Q + c₁)`, with five fixed integers.

* **`numP_deg`** (`decide +kernel`): `N² X₀^56 F_Q(y)` is a polynomial of degree `≤ 40` in `X₀`.
  This is contact `20`: `|F_Q(walk)| ≤ S / (N² X₀^16)` (`form_abs_le`).
* `disc_eq`, `E_pos`, `not_square_between`, **`nonsquare_at`**: the discriminant is
  `(b₀ Q)² − E` with `E = 4 a c₁ − b₁² > 0`.  So for large `Q` it lies strictly between
  `(b₀ Q − 1)²` and `(b₀ Q)²`: the root is irrational at every large scale, with no congruence
  argument needed.
* `near_root`: if `F(y + t) = ε + δ t + a t²` and `4|a||ε| < δ²`, there is a root within
  `2|ε|/|δ|` (intermediate values).  **`root_at`**: here `|δ| ≥ b₀ Q / 2`, so the root is within
  `4S/(N² b₀) · Q^-5` of the walk value.
* `height_at`: the height is `≍ Q`.
* **`sharp`**: there are `K > 0` and `p₀` such that at every scale `I = 52 p`, `p ≥ p₀`, there is
  a quadratic irrational `α` of height `H ≥ 2^I` with `|walk p − α| ≤ K / H^5`.

With `exponent_five_walk` (`|walk − α| ≥ C / H^5` on `H ≥ 2^(I/2)`) the height exponent of the
`(8,8,8)` walk against quadratic irrationals is exactly `5`, both directions, kernel-checked.
-/

namespace NormalNumbers.SqrtTwoRoutes.Sharp888

open NormalNumbers.SqrtTwoRoutes.FFCertificate NormalNumbers.SqrtTwoRoutes.SpliceWalk888

/-- **A root near a near-zero.**  If `F(y + t) = ε + δ t + a t²` and `4 |a| |ε| < δ²`, then `F` has
a root within `2 |ε| / |δ|` of `y` (intermediate values between `y` and `y − 2ε/δ`). -/
theorem near_root {F : ℝ → ℝ} (hc : Continuous F) {y a δ ε : ℝ}
    (hF : ∀ t, F (y + t) = ε + δ * t + a * t ^ 2) (hδ : δ ≠ 0) (hs : 4 * |a| * |ε| < δ ^ 2) :
    ∃ α, F α = 0 ∧ |y - α| ≤ 2 * |ε| / |δ| := by
  set t := -2 * ε / δ with ht
  have hFt : F (y + t) = -ε * (1 - 4 * a * ε / δ ^ 2) := by
    rw [hF, ht]; field_simp; ring
  have hpos : 0 < 1 - 4 * a * ε / δ ^ 2 := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    have : |4 * a * ε / δ ^ 2| < 1 := by
      rw [abs_div, abs_of_pos hδ2, div_lt_one hδ2, abs_mul, abs_mul]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using hs
    linarith [le_abs_self (4 * a * ε / δ ^ 2)]
  have hF0 : F y = ε := by simpa using hF 0
  have hmem : (0 : ℝ) ∈ Set.uIcc (F y) (F (y + t)) := by
    rw [hF0, hFt]
    rcases le_total 0 ε with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by nlinarith, h⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h, by nlinarith⟩)
  obtain ⟨α, hα, hFα⟩ := intermediate_value_uIcc (hc.continuousOn) hmem
  refine ⟨α, hFα, ?_⟩
  have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc_left hα)
  rw [Set.mem_uIcc] at hα
  have ht' : |t| = 2 * |ε| / |δ| := by
    rw [ht, abs_div, abs_mul]; norm_num
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), ← ht']
    calc α - y ≤ (y + t) - y := by linarith
      _ = t := by ring
      _ ≤ |t| := le_abs_self t
  · rw [abs_of_nonneg (by linarith), ← ht']
    calc y - α ≤ y - (y + t) := by linarith
      _ = -t := by ring
      _ ≤ |t| := neg_le_abs t

/-- An integer strictly between consecutive squares is not a square. -/
theorem not_square_between {n x : ℤ} (hn : 1 ≤ n) (h1 : (n - 1) ^ 2 < x) (h2 : x < n ^ 2) :
    ¬ IsSquare x := by
  rintro ⟨r, rfl⟩
  have e : r * r = |r| ^ 2 := by rw [sq_abs]; ring
  rw [e] at h1 h2
  have a1 : n - 1 < |r| := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [abs_nonneg r]
  have a2 : |r| < n := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [abs_nonneg r]
  omega

/-- The `h = 4` Hermite–Padé anchor of `exact_splice.best_forms` (contact `20`, derivative order
`0`), cleared to integers: `F_Q = a Z² + (b₀ Q + b₁) Z + (c₀ Q + c₁)`, `Q = X₀^4 = 2^I`. -/
def a0 : ℤ := 16540175155968000
def b0 : ℤ := 1218346260697123773480960
def b1 : ℤ := -30874993624473600
def c0 : ℤ := -1137123176650648855248896
def c1 : ℤ := 232664882312385602491

/-- `N² X₀^56 F_Q(y)` as a polynomial in `X₀`. -/
def numP : IP :=
  padd (padd (psmul a0 (pmul Cert.c888_Y Cert.c888_Y))
    (pmul [b1, 0, 0, 0, b0] (psmul Cert.c888_N (pshift 28 Cert.c888_Y))))
    (psmul (Cert.c888_N * Cert.c888_N) (pshift 56 [c1, 0, 0, 0, c0]))

/-- **Contact 20**: the numerator has degree `≤ 40`, so `F_Q(y) = O(X₀^-16) = O(Q^-4)`. -/
theorem numP_deg : (numP.drop 41).all (· == 0) = true := by decide +kernel

theorem numP_eval {z : ℝ} (hz : z ≠ 0) :
    peval numP z = (Cert.c888_N : ℝ) ^ 2 * z ^ 56 * (a0 * Cert.c888_12.yval z ^ 2 +
      (b0 * z ^ 4 + b1) * Cert.c888_12.yval z + (c0 * z ^ 4 + c1)) := by
  have hN : (Cert.c888_N : ℝ) ≠ 0 := by norm_num [Cert.c888_N]
  have hY : peval Cert.c888_Y z = Cert.c888_N * z ^ 28 * Cert.c888_12.yval z := by
    have : (Cert.c888_N : ℝ) * z ^ 28 ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hz)
    simp only [Cert.yval]; rw [show Cert.c888_12.Y = Cert.c888_Y from rfl,
      show Cert.c888_12.N = Cert.c888_N from rfl, show Cert.c888_12.J = 28 from rfl]
    field_simp
  simp only [numP, peval_padd, peval_pmul, peval_psmul, peval_pshift, peval_cons, peval_nil, hY]
  push_cast; ring

/-- The discriminant is `(b₀ Q)² − E` with `E = 4 a c₁ − b₁² > 0`. -/
theorem disc_eq (Q : ℤ) : (b0 * Q + b1) ^ 2 - 4 * a0 * (c0 * Q + c1) =
    (b0 * Q) ^ 2 - (4 * a0 * c1 - b1 ^ 2) := by
  have h : 2 * b0 * b1 - 4 * a0 * c0 = 0 := by norm_num [a0, b0, b1, c0]
  linear_combination Q * h

theorem E_pos : 0 < 4 * a0 * c1 - b1 ^ 2 := by norm_num [a0, b1, c1]

/-- Coefficient mass of `Y` (bounds the walk) and of the numerator (bounds `F_Q(y)`). -/
noncomputable def SY : ℝ := FieldSpecialization.lowSum (toPoly Cert.c888_Y) 29
noncomputable def SN : ℝ := FieldSpecialization.lowSum (toPoly numP) 41

theorem walk_abs_le {z : ℝ} (hz : 1 ≤ z) : |Cert.c888_12.yval z| ≤ SY / Cert.c888_N := by
  have hN : (0 : ℝ) < Cert.c888_N := by norm_num [Cert.c888_N]
  have z0 : 0 < z := by linarith
  have h := FieldSpecialization.eval_le (toPoly Cert.c888_Y)
    (natDegree_toPoly' _ (by decide : (Cert.c888_Y.drop 29).all (· == 0) = true)) hz
  rw [eval_toPoly] at h
  simp only [Cert.yval, show Cert.c888_12.Y = Cert.c888_Y from rfl,
    show Cert.c888_12.N = Cert.c888_N from rfl, show Cert.c888_12.J = 28 from rfl]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Cert.c888_N * z ^ 28), div_le_div_iff₀
    (by positivity) hN]
  calc |peval Cert.c888_Y z| * Cert.c888_N ≤ SY * z ^ 28 * Cert.c888_N :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = SY * (Cert.c888_N * z ^ 28) := by ring

theorem form_abs_le {z : ℝ} (hz : 1 ≤ z) :
    |a0 * Cert.c888_12.yval z ^ 2 + (b0 * z ^ 4 + b1) * Cert.c888_12.yval z + (c0 * z ^ 4 + c1)| ≤
      SN / ((Cert.c888_N : ℝ) ^ 2 * z ^ 16) := by
  have hN : (0 : ℝ) < (Cert.c888_N : ℝ) ^ 2 := by norm_num [Cert.c888_N]
  have z0 : 0 < z := by linarith
  have h := FieldSpecialization.eval_le (toPoly numP) (natDegree_toPoly' _ numP_deg) hz
  rw [eval_toPoly, numP_eval z0.ne'] at h
  set f := a0 * Cert.c888_12.yval z ^ 2 + (b0 * z ^ 4 + b1) * Cert.c888_12.yval z +
    (c0 * z ^ 4 + c1)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Cert.c888_N : ℝ) ^ 2 * z ^ 56)] at h
  rw [le_div_iff₀ (by positivity)]
  have e : (Cert.c888_N : ℝ) ^ 2 * z ^ 56 = (Cert.c888_N : ℝ) ^ 2 * z ^ 16 * z ^ 40 := by ring
  rw [e] at h
  have hz40 : 0 < z ^ 40 := by positivity
  have hS : FieldSpecialization.lowSum (toPoly numP) (40 + 1) = SN := rfl
  rw [hS] at h
  have : |f| * ((Cert.c888_N : ℝ) ^ 2 * z ^ 16) * z ^ 40 ≤ SN * z ^ 40 := by linarith
  exact le_of_mul_le_mul_right this hz40

/-- The scale threshold: past it, every estimate below holds. -/
noncomputable def Rth : ℝ :=
  2 * (|(b1 : ℝ)| + 2 * |(a0 : ℝ)| * (SY / Cert.c888_N)) / b0 +
    16 * |(a0 : ℝ)| * SN / ((Cert.c888_N : ℝ) ^ 2 * (b0 : ℝ) ^ 2) +
    |((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ)| + |(b1 : ℝ)| + 2

theorem hN2 : (0 : ℝ) < (Cert.c888_N : ℝ) ^ 2 := by norm_num [Cert.c888_N]
theorem hNp : (0 : ℝ) < (Cert.c888_N : ℝ) := by norm_num [Cert.c888_N]
theorem hb0 : (2 : ℝ) ≤ b0 := by norm_num [b0]
theorem hb0p : (0 : ℝ) < b0 := by linarith [hb0]

-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
theorem Rth_parts {z : ℝ} (hz : Rth < z) :
    2 * (|(b1 : ℝ)| + 2 * |(a0 : ℝ)| * (SY / Cert.c888_N)) / b0 < z ∧
      16 * |(a0 : ℝ)| * SN / ((Cert.c888_N : ℝ) ^ 2 * (b0 : ℝ) ^ 2) < z ∧
      |((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ)| + 1 < z ∧ |(b1 : ℝ)| + 1 < z := by
  have SN0 : 0 ≤ SN := FieldSpecialization.lowSum_nonneg _ _
  have SY0 : 0 ≤ SY := FieldSpecialization.lowSum_nonneg _ _
  have h1 : 0 ≤ 2 * (|(b1 : ℝ)| + 2 * |(a0 : ℝ)| * (SY / Cert.c888_N)) / b0 :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) (abs_nonneg _)) (div_nonneg SY0 hNp.le)))) hb0p.le
  have h2 : 0 ≤ 16 * |(a0 : ℝ)| * SN / ((Cert.c888_N : ℝ) ^ 2 * (b0 : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) SN0)
      (mul_nonneg hN2.le (sq_nonneg _))
  have h3 := abs_nonneg ((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ)
  have h4 := abs_nonneg (b1 : ℝ)
  unfold Rth at hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
/-- Past the threshold the discriminant of `F_Q` is not a square. -/
theorem nonsquare_at {Q : ℤ} (hQ : |((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ)| + 1 < Q) :
    ¬ IsSquare ((b0 * Q + b1) ^ 2 - 4 * a0 * (c0 * Q + c1)) := by
  rw [disc_eq]
  have hQE : 4 * a0 * c1 - b1 ^ 2 + 1 < Q := by
    have : ((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ) + 1 < Q := by
      linarith [le_abs_self ((4 * a0 * c1 - b1 ^ 2 : ℤ) : ℝ)]
    exact_mod_cast this
  have hb0' : (2 : ℤ) ≤ b0 := by norm_num [b0]
  have hE := E_pos
  have hQ1 : (1 : ℤ) ≤ Q := by linarith
  apply not_square_between (n := b0 * Q) (by nlinarith)
  · nlinarith
  · linarith

-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
/-- Past the threshold `F_Q` has a root within `4 S / (N² b₀) · Q^-5` of the walk value. -/
theorem root_at {z : ℝ} (z1 : 1 ≤ z) (hz : Rth < z) :
    ∃ α : ℝ, (a0 : ℝ) * α ^ 2 + (b0 * z ^ 4 + b1) * α + (c0 * z ^ 4 + c1) = 0 ∧
      |Cert.c888_12.yval z - α| ≤ 4 * SN / ((Cert.c888_N : ℝ) ^ 2 * b0) / (z ^ 4) ^ 5 := by
  obtain ⟨R1, R2, -, -⟩ := Rth_parts hz
  have SN0 : 0 ≤ SN := FieldSpecialization.lowSum_nonneg _ _
  have z0 : 0 < z := by linarith
  have hz8 : z ≤ z ^ 8 := le_self_pow₀ z1 (by norm_num)
  set y := Cert.c888_12.yval z
  have hyB : |y| ≤ SY / Cert.c888_N := walk_abs_le z1
  set Bq : ℝ := b0 * z ^ 4 + b1
  set Cq : ℝ := c0 * z ^ 4 + c1
  set ε : ℝ := a0 * y ^ 2 + Bq * y + Cq
  set δ : ℝ := 2 * a0 * y + Bq
  have hε : |ε| ≤ SN / ((Cert.c888_N : ℝ) ^ 2 * z ^ 16) := form_abs_le z1
  have hbz : (0 : ℝ) < b0 * z ^ 4 / 2 := div_pos (mul_pos hb0p (pow_pos z0 4)) two_pos
  have hδ : (b0 : ℝ) * z ^ 4 / 2 ≤ |δ| := by
    have h1 : |2 * (a0 : ℝ) * y| ≤ 2 * |(a0 : ℝ)| * (SY / Cert.c888_N) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hyB (mul_nonneg (by norm_num) (abs_nonneg _))
    have h2 : 2 * (|(b1 : ℝ)| + 2 * |(a0 : ℝ)| * (SY / Cert.c888_N)) < b0 * z ^ 4 := by
      have := R1; rw [div_lt_iff₀ hb0p] at this
      have : (b0 : ℝ) * z ≤ b0 * z ^ 4 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ z1 (by norm_num)) hb0p.le
      linarith
    have h3 : |δ| ≥ |(b0 : ℝ) * z ^ 4| - |(b1 : ℝ)| - |2 * (a0 : ℝ) * y| := by
      have := abs_sub_abs_le_abs_sub ((b0 : ℝ) * z ^ 4) (-(b1 : ℝ) - 2 * a0 * y)
      have e : (b0 : ℝ) * z ^ 4 - (-(b1 : ℝ) - 2 * a0 * y) = δ := by simp only [δ, Bq]; ring
      rw [e] at this
      linarith [abs_sub (-(b1 : ℝ)) (2 * (a0 : ℝ) * y), abs_neg (b1 : ℝ)]
    rw [abs_of_pos (mul_pos hb0p (pow_pos z0 4))] at h3
    linarith
  have hδ0 : δ ≠ 0 := by
    intro h; rw [h, abs_zero] at hδ; linarith
  have hs : 4 * |(a0 : ℝ)| * |ε| < δ ^ 2 := by
    have hz16 : 1 ≤ z ^ 16 := one_le_pow₀ z1
    have e1 : 4 * |(a0 : ℝ)| * |ε| ≤ 4 * |(a0 : ℝ)| * SN / (Cert.c888_N : ℝ) ^ 2 := by
      have h4a : 0 ≤ 4 * |(a0 : ℝ)| := mul_nonneg (by norm_num) (abs_nonneg _)
      have : SN / ((Cert.c888_N : ℝ) ^ 2 * z ^ 16) ≤ SN / (Cert.c888_N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left SN0 hN2 (by nlinarith [hN2])
      calc 4 * |(a0 : ℝ)| * |ε| ≤ 4 * |(a0 : ℝ)| * (SN / (Cert.c888_N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hε.trans this) h4a
        _ = _ := by ring
    have e2 : ((b0 : ℝ) * z ^ 4 / 2) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ hbz.le hδ 2
    have e3 : 4 * |(a0 : ℝ)| * SN / (Cert.c888_N : ℝ) ^ 2 < ((b0 : ℝ) * z ^ 4 / 2) ^ 2 := by
      have := R2
      rw [div_lt_iff₀ (mul_pos hN2 (pow_pos hb0p 2))] at this
      rw [div_lt_iff₀ hN2]
      have hk : 0 ≤ (Cert.c888_N : ℝ) ^ 2 * (b0 : ℝ) ^ 2 := mul_nonneg hN2.le (sq_nonneg _)
      have h8 := mul_le_mul_of_nonneg_right hz8 hk
      have e : ((b0 : ℝ) * z ^ 4 / 2) ^ 2 * (Cert.c888_N : ℝ) ^ 2 =
          z ^ 8 * ((Cert.c888_N : ℝ) ^ 2 * (b0 : ℝ) ^ 2) / 4 := by ring
      rw [e]; linarith
    linarith
  have hF : ∀ t, (a0 : ℝ) * (y + t) ^ 2 + Bq * (y + t) + Cq = ε + δ * t + a0 * t ^ 2 := by
    intro t; simp only [ε, δ]; ring
  obtain ⟨α, hα, hdist⟩ := near_root (F := fun Z => (a0 : ℝ) * Z ^ 2 + Bq * Z + Cq)
    (by fun_prop) hF hδ0 hs
  refine ⟨α, hα, ?_⟩
  calc |y - α| ≤ 2 * |ε| / |δ| := hdist
    _ ≤ 2 * (SN / ((Cert.c888_N : ℝ) ^ 2 * z ^ 16)) / ((b0 : ℝ) * z ^ 4 / 2) := by
        apply div_le_div₀ (mul_nonneg (by norm_num) (div_nonneg SN0 (mul_nonneg hN2.le
          (pow_pos z0 16).le))) (by linarith) hbz hδ
    _ = 4 * SN / ((Cert.c888_N : ℝ) ^ 2 * b0) / (z ^ 4) ^ 5 := by
        have := hN2.ne'; have := hb0p.ne'; have := (pow_pos z0 4).ne'
        field_simp; ring

-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
/-- The height of `F_Q` is `≍ Q`. -/
theorem height_at {z : ℝ} (z1 : 1 ≤ z) (hz : Rth < z) :
    z ^ 4 ≤ max (max |(a0 : ℝ)| |(b0 : ℝ) * z ^ 4 + b1|) |(c0 : ℝ) * z ^ 4 + c1| ∧
      max (max |(a0 : ℝ)| |(b0 : ℝ) * z ^ 4 + b1|) |(c0 : ℝ) * z ^ 4 + c1| ≤
        (|(a0 : ℝ)| + |(b0 : ℝ)| + |(b1 : ℝ)| + |(c0 : ℝ)| + |(c1 : ℝ)|) * z ^ 4 := by
  obtain ⟨-, -, -, R4⟩ := Rth_parts hz
  have z0 : 0 < z := by linarith
  have z4p : 0 < z ^ 4 := pow_pos z0 4
  have hz4 : z ≤ z ^ 4 := le_self_pow₀ z1 (by norm_num)
  have hz4' : 1 ≤ z ^ 4 := one_le_pow₀ z1
  have na := abs_nonneg (a0 : ℝ)
  have nb0 := abs_nonneg (b0 : ℝ)
  have nb1 := abs_nonneg (b1 : ℝ)
  have nc0 := abs_nonneg (c0 : ℝ)
  have nc1 := abs_nonneg (c1 : ℝ)
  refine ⟨?_, max_le (max_le ?_ ?_) ?_⟩
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : 2 * z ^ 4 ≤ (b0 : ℝ) * z ^ 4 := mul_le_mul_of_nonneg_right hb0 z4p.le
    have h3 := neg_abs_le (b1 : ℝ)
    rw [abs_of_pos (by linarith)]
    linarith
  · nlinarith
  · have := abs_add_le ((b0 : ℝ) * z ^ 4) (b1 : ℝ)
    rw [abs_mul, abs_of_pos z4p] at this
    nlinarith
  · have := abs_add_le ((c0 : ℝ) * z ^ 4) (c1 : ℝ)
    rw [abs_mul, abs_of_pos z4p] at this
    nlinarith

-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
/-- **Exponent 5 is attained (the lower half).**  There are `K > 0` and `p₀` such that at every
scale `I = 52 p`, `p ≥ p₀`, the anchor `F_Q` (`Q = 2^I`) has nonsquare discriminant, height
`H ≥ 2^I`, and a real root `α` with `|walk p − α| ≤ K / H^5`.  With
`WalkExponent888.exponent_five_walk` this pins the height exponent of the walk at exactly `5`. -/
theorem sharp : ∃ K > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∃ A B C : ℤ, ¬ IsSquare (B ^ 2 - 4 * A * C) ∧
    ∃ α : ℝ, (A : ℝ) * α ^ 2 + B * α + C = 0 ∧
      (2 : ℝ) ^ (52 * p) ≤ max (max |(A : ℝ)| |(B : ℝ)|) |(C : ℝ)| ∧
      |walk p - α| ≤ K / (max (max |(A : ℝ)| |(B : ℝ)|) |(C : ℝ)|) ^ 5 := by
  set M : ℝ := |(a0 : ℝ)| + |(b0 : ℝ)| + |(b1 : ℝ)| + |(c0 : ℝ)| + |(c1 : ℝ)|
  have M0 : 0 < M := by
    have : (0 : ℝ) < |(b0 : ℝ)| := by rw [abs_of_pos hb0p]; exact hb0p
    have := abs_nonneg (a0 : ℝ); have := abs_nonneg (b1 : ℝ); have := abs_nonneg (c0 : ℝ)
    have := abs_nonneg (c1 : ℝ)
    simp only [M]; linarith
  have SN0 : 0 ≤ SN := FieldSpecialization.lowSum_nonneg _ _
  set K0 : ℝ := 4 * (SN + 1) / ((Cert.c888_N : ℝ) ^ 2 * b0)
  have K0p : 0 < K0 := div_pos (by linarith) (mul_pos hN2 hb0p)
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt Rth (by norm_num : (1 : ℝ) < 2)
  refine ⟨K0 * M ^ 5, mul_pos K0p (pow_pos M0 5), p₀, fun p hp => ?_⟩
  set z : ℝ := (2 : ℝ) ^ (13 * p) with hzdef
  have hzR : Rth < z := hp₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have z1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have z0 : 0 < z := by linarith
  set Q : ℤ := 2 ^ (52 * p)
  have hQ : (Q : ℝ) = z ^ 4 := by
    simp only [Q, hzdef]; push_cast; rw [← pow_mul]; ring_nf
  obtain ⟨-, -, R3, -⟩ := Rth_parts hzR
  have hz4 : z ≤ z ^ 4 := le_self_pow₀ z1 (by norm_num)
  refine ⟨a0, b0 * Q + b1, c0 * Q + c1, nonsquare_at (by rw [hQ]; linarith), ?_⟩
  obtain ⟨α, hα, hd⟩ := root_at z1 hzR
  obtain ⟨hlo, hhi⟩ := height_at z1 hzR
  have hcast : ((b0 * Q + b1 : ℤ) : ℝ) = b0 * z ^ 4 + b1 ∧
      ((c0 * Q + c1 : ℤ) : ℝ) = c0 * z ^ 4 + c1 := by
    constructor <;> push_cast <;> rw [hQ]
  rw [hcast.1, hcast.2]
  have h52 : (2 : ℝ) ^ (52 * p) = z ^ 4 := by rw [hzdef, ← pow_mul]; ring_nf
  refine ⟨α, hα, h52 ▸ hlo, ?_⟩
  set H := max (max |(a0 : ℝ)| |(b0 : ℝ) * z ^ 4 + b1|) |(c0 : ℝ) * z ^ 4 + c1|
  have hH0 : 0 < H := lt_of_lt_of_le (pow_pos z0 4) hlo
  have hy : walk p = Cert.c888_12.yval z := walk_eq p
  rw [hy]
  have hH5 : H ^ 5 ≤ M ^ 5 * (z ^ 4) ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hH0.le hhi 5
  calc |Cert.c888_12.yval z - α| ≤ 4 * SN / ((Cert.c888_N : ℝ) ^ 2 * b0) / (z ^ 4) ^ 5 := hd
    _ ≤ K0 / (z ^ 4) ^ 5 := by
        apply div_le_div_of_nonneg_right _ (pow_pos (pow_pos z0 4) 5).le
        apply div_le_div_of_nonneg_right _ (mul_pos hN2 hb0p).le
        linarith
    _ ≤ K0 * M ^ 5 / H ^ 5 := by
        rw [div_le_div_iff₀ (pow_pos (pow_pos z0 4) 5) (pow_pos hH0 5)]
        have e : K0 * (M ^ 5 * (z ^ 4) ^ 5) = K0 * M ^ 5 * (z ^ 4) ^ 5 := by ring
        linarith [mul_le_mul_of_nonneg_left hH5 K0p.le]

end NormalNumbers.SqrtTwoRoutes.Sharp888
