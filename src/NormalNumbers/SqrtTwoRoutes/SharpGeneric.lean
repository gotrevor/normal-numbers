/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.Sharp888

/-!
# Sharpness from an `h = 4` anchor, for any walk shape

Read `Sharp888.lean` (the hand-written `(8,8,8)` case).

A walk value `y = Y(X₀) / (N X₀^J)` and an integer anchor `F = A Z² + B Z + C` with
`A, B, C ∈ ℤ[X₀]` of degree `≤ 4` (`Q = X₀^4`) are bundled as `Data`.  `Data.check` is a `Bool`
(checked per shape by `decide +kernel`) asserting:

* **contact `M`**: `N² X₀^(2J) F(y) = numP(X₀)` has degree `≤ 2J + 4 − M`;
* **discriminant**: `B² − 4AC = P² + R` in `ℤ[X₀]`, `P` of degree `4` with leading coefficient
  `≥ 1`, `R ≠ 0` of degree `dR < 4`;
* **derivative**: `L = 2 A₄ Y_J + B₄ N ≠ 0` (so `F'(y) ≍ (L/N) X₀^4`), and `|B₄| ≥ 2`.

**`sharp`**: then there are `K > 0` and `z₀` such that for every integer `z > z₀` the integer
quadratic `F` at `X₀ = z` has nonsquare discriminant (it lies strictly between `(P − 1)²` and
`P²` if `R < 0`, between `P²` and `(P + 1)²` if `R > 0`), height `H ≥ z^4`, and a real root
`α` with `|y(z) − α|^4 ≤ K / H^M`, i.e. exponent `M/4`.
The proof is `Sharp888`'s: `near_root` (intermediate values) with `|F(y)| ≤ e X₀^(4−M)` and
`|F'(y)| ≥ |L| X₀^4 / (2N)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SharpGeneric

open Polynomial
open NormalNumbers.SqrtTwoRoutes.FFCertificate

/-- `p` vanishes from index `k` on. -/
abbrev dz (p : IP) (k : ℕ) : Bool := (p.drop k).all (· == 0)

/-- Mass of the coefficients of `p` below index `k`. -/
noncomputable def lo (p : IP) (k : ℕ) : ℝ := FieldSpecialization.lowSum (toPoly p) k

theorem lo_nonneg (p : IP) (k : ℕ) : 0 ≤ lo p k := FieldSpecialization.lowSum_nonneg _ _

theorem ev_le (p : IP) {k : ℕ} (h : dz p (k + 1) = true) {z : ℝ} (hz : 1 ≤ z) :
    |peval p z| ≤ lo p (k + 1) * z ^ k := by
  have := FieldSpecialization.eval_le (toPoly p) (natDegree_toPoly' p h) hz
  rwa [eval_toPoly] at this

theorem ev_lead (p : IP) {k : ℕ} (h : dz p (k + 1) = true) {z : ℝ} (hz : 1 ≤ z) :
    |peval p z - (p.getD k 0 : ℝ) * z ^ k| * z ≤ lo p k * z ^ k := by
  have := FieldSpecialization.eval_sub_lead (toPoly p) (natDegree_toPoly' p h) hz
  rwa [eval_toPoly, coeff_toPoly] at this

/-- A polynomial takes the sign of its leading coefficient past its lower mass. -/
theorem lead_sign (p : IP) {k : ℕ} (h : dz p (k + 1) = true) {z : ℝ} (hz : 1 ≤ z)
    (hl : lo p k < z) :
    (p.getD k 0 < 0 → peval p z < 0) ∧ (0 < p.getD k 0 → 0 < peval p z) := by
  have z0 : 0 < z := by linarith
  have hzk : 0 < z ^ k := pow_pos z0 _
  have h1 := ev_lead p h hz
  have h2 : |peval p z - (p.getD k 0 : ℝ) * z ^ k| < z ^ k := by
    have : |peval p z - (p.getD k 0 : ℝ) * z ^ k| * z < z ^ k * z := by
      have := mul_lt_mul_of_pos_right hl hzk; linarith
    exact lt_of_mul_lt_mul_right this z0.le
  have h3 := abs_lt.mp h2
  constructor
  · intro hc
    have : (p.getD k 0 : ℝ) ≤ -1 := by
      have : p.getD k 0 ≤ -1 := by omega
      exact_mod_cast this
    nlinarith
  · intro hc
    have : (1 : ℝ) ≤ (p.getD k 0 : ℝ) := by
      have : 1 ≤ p.getD k 0 := by omega
      exact_mod_cast this
    nlinarith

/-- An `h = 4` sharpness anchor for the walk `y = Y(X₀) / (N X₀^J)`. -/
structure Data where
  A : IP
  B : IP
  C : IP
  P : IP
  R : IP
  dR : ℕ
  Y : IP
  N : ℤ
  J : ℕ
  M : ℕ

namespace Data

variable (d : Data)

/-- `N² X₀^(2J) F(y)` as a polynomial in `X₀`. -/
def numP : IP :=
  padd (padd (pmul d.A (pmul d.Y d.Y)) (psmul d.N (pmul d.B (pshift d.J d.Y))))
    (psmul (d.N * d.N) (pshift (2 * d.J) d.C))

/-- `B² − 4AC − (P² + R)`. -/
def disc : IP := psub (psub (pmul d.B d.B) (psmul 4 (pmul d.A d.C))) (padd (pmul d.P d.P) d.R)

/-- `N` times the leading coefficient of `F'(y)`. -/
def L : ℤ := 2 * d.A.getD 4 0 * d.Y.getD d.J 0 + d.B.getD 4 0 * d.N

/-- The decidable certificate. -/
def check : Bool :=
  dz d.A 5 && dz d.B 5 && dz d.C 5 && dz d.P 5 && dz d.R 4 && dz d.R (d.dR + 1) &&
    dz d.Y (d.J + 1) && d.disc.all (· == 0) && dz d.numP (2 * d.J + 4 - d.M + 1) &&
    decide (d.R.getD d.dR 0 ≠ 0) && decide (1 ≤ d.P.getD 4 0) &&
    decide (2 ≤ |d.B.getD 4 0|) && decide (d.L ≠ 0) && decide (0 < d.N) && decide (4 ≤ d.M) &&
    decide (d.M ≤ 2 * d.J + 4)

/-- The certificate, unpacked. -/
structure Facts : Prop where
  hA : dz d.A (4 + 1) = true
  hB : dz d.B (4 + 1) = true
  hC : dz d.C (4 + 1) = true
  hP : dz d.P (4 + 1) = true
  hR4 : dz d.R (3 + 1) = true
  hRd : dz d.R (d.dR + 1) = true
  hY : dz d.Y (d.J + 1) = true
  hdisc : d.disc.all (· == 0) = true
  hnum : dz d.numP (2 * d.J + 4 - d.M + 1) = true
  hR0 : d.R.getD d.dR 0 ≠ 0
  hP1 : 1 ≤ d.P.getD 4 0
  hB2 : 2 ≤ |d.B.getD 4 0|
  hL : d.L ≠ 0
  hN : 0 < d.N
  hM4 : 4 ≤ d.M
  hMJ : d.M ≤ 2 * d.J + 4

theorem facts (h : d.check = true) : d.Facts := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- The specialized walk value. -/
noncomputable def yv (z : ℝ) : ℝ := peval d.Y z / (d.N * z ^ d.J)

/-- The anchor at the walk value. -/
noncomputable def form (z : ℝ) : ℝ :=
  peval d.A z * d.yv z ^ 2 + peval d.B z * d.yv z + peval d.C z

/-- The contact constant `e = SN / N²`. -/
noncomputable def e : ℝ := lo d.numP (2 * d.J + 4 - d.M + 1) / (d.N : ℝ) ^ 2

/-- The derivative error constant. -/
noncomputable def K1 : ℝ :=
  2 * lo d.A 4 * (|(d.Y.getD d.J 0 : ℝ)| + lo d.Y d.J) + 2 * |(d.A.getD 4 0 : ℝ)| * lo d.Y d.J +
    d.N * lo d.B 4

/-- The scale threshold. -/
noncomputable def Rth : ℝ :=
  2 * d.K1 + 16 * lo d.A 5 * d.e * (d.N : ℝ) ^ 2 + lo d.R d.dR + lo d.P 4 + lo d.R 4 + lo d.B 4 + 2

variable {d}

theorem Npos (F : d.Facts) : (0 : ℝ) < d.N := by exact_mod_cast F.hN

theorem e_nonneg (d : Data) : 0 ≤ d.e :=
  div_nonneg (lo_nonneg _ _) (sq_nonneg _)

theorem K1_nonneg (F : d.Facts) : 0 ≤ d.K1 := by
  have := lo_nonneg d.A 4; have := lo_nonneg d.Y d.J; have := lo_nonneg d.B 4
  have := abs_nonneg (d.Y.getD d.J 0 : ℝ); have := abs_nonneg (d.A.getD 4 0 : ℝ)
  have := Npos F
  unfold K1; positivity

theorem Rth_parts (F : d.Facts) {z : ℝ} (hz : d.Rth < z) :
    2 * d.K1 < z ∧ 16 * lo d.A 5 * d.e * (d.N : ℝ) ^ 2 < z ∧ lo d.R d.dR < z ∧
      lo d.P 4 + lo d.R 4 + 1 < z ∧ lo d.B 4 < z ∧ 1 < z := by
  have := K1_nonneg F; have := e_nonneg d
  have h2 : 0 ≤ 16 * lo d.A 5 * d.e * (d.N : ℝ) ^ 2 := by
    have := lo_nonneg d.A 5; positivity
  have := lo_nonneg d.R d.dR; have := lo_nonneg d.P 4; have := lo_nonneg d.R 4
  have := lo_nonneg d.B 4
  unfold Rth at hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The numerator identity. -/
theorem numP_eval (z : ℝ) : peval d.numP z = peval d.A z * peval d.Y z ^ 2 +
    d.N * z ^ d.J * peval d.Y z * peval d.B z + (d.N : ℝ) ^ 2 * z ^ (2 * d.J) * peval d.C z := by
  simp only [numP, peval_padd, peval_pmul, peval_psmul, peval_pshift]
  push_cast; ring

theorem peval_Y (F : d.Facts) {z : ℝ} (hz : z ≠ 0) :
    peval d.Y z = d.N * z ^ d.J * d.yv z := by
  have hN : (d.N : ℝ) ≠ 0 := (Npos F).ne'
  have : (d.N : ℝ) * z ^ d.J ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hz)
  unfold yv; field_simp

/-- **Contact `M`**: `|F(y)| X₀^M ≤ e X₀^4`. -/
theorem form_le (F : d.Facts) {z : ℝ} (hz : 1 ≤ z) : |d.form z| * z ^ d.M ≤ d.e * z ^ 4 := by
  have z0 : 0 < z := by linarith
  have hN := Npos F
  have hk : 0 < (d.N : ℝ) ^ 2 * z ^ (2 * d.J) := by positivity
  have hn : peval d.numP z = (d.N : ℝ) ^ 2 * z ^ (2 * d.J) * d.form z := by
    rw [numP_eval, peval_Y F z0.ne']; unfold form; ring
  have h := ev_le d.numP F.hnum hz
  rw [hn, abs_mul, abs_of_pos hk] at h
  have hM : z ^ (2 * d.J + 4 - d.M) * z ^ d.M = z ^ (2 * d.J) * z ^ 4 := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel F.hMJ]
  have key : (d.N : ℝ) ^ 2 * z ^ (2 * d.J) * (|d.form z| * z ^ d.M) ≤
      (d.N : ℝ) ^ 2 * z ^ (2 * d.J) * (d.e * z ^ 4) := by
    have e1 : (d.N : ℝ) ^ 2 * z ^ (2 * d.J) * (d.e * z ^ 4) =
        lo d.numP (2 * d.J + 4 - d.M + 1) * (z ^ (2 * d.J + 4 - d.M) * z ^ d.M) := by
      rw [hM]; unfold e; field_simp
    rw [e1, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg z0.le _)
  exact le_of_mul_le_mul_left key hk

/-- **The derivative error**: `|N F'(y) − L X₀^4| X₀ ≤ K1 X₀^4`. -/
theorem deriv_err (F : d.Facts) {z : ℝ} (hz : 1 ≤ z) :
    |d.N * (2 * peval d.A z * d.yv z + peval d.B z) - d.L * z ^ 4| * z ≤ d.K1 * z ^ 4 := by
  have z0 : 0 < z := by linarith
  have hN := Npos F
  set Yt : ℝ := (d.Y.getD d.J 0 : ℝ)
  set A4 : ℝ := (d.A.getD 4 0 : ℝ)
  set B4 : ℝ := (d.B.getD 4 0 : ℝ)
  set Ny : ℝ := d.N * d.yv z
  set a := peval d.A z
  set b := peval d.B z
  have hNy : |Ny - Yt| * z ≤ lo d.Y d.J := by
    have h := ev_lead d.Y F.hY hz
    have hzJ : 0 < z ^ d.J := pow_pos z0 _
    have e1 : peval d.Y z - Yt * z ^ d.J = (Ny - Yt) * z ^ d.J := by
      rw [peval_Y F z0.ne']; simp only [Ny]; ring
    rw [e1, abs_mul, abs_of_pos hzJ] at h
    have : |Ny - Yt| * z * z ^ d.J ≤ lo d.Y d.J * z ^ d.J := by linarith
    exact le_of_mul_le_mul_right this hzJ
  have hNyB : |Ny| ≤ |Yt| + lo d.Y d.J := by
    have h1 : |Ny - Yt| ≤ lo d.Y d.J := by
      have := abs_nonneg (Ny - Yt); nlinarith
    have := abs_sub_abs_le_abs_sub Ny Yt
    linarith
  have ha : |a - A4 * z ^ 4| * z ≤ lo d.A 4 * z ^ 4 := ev_lead d.A F.hA hz
  have hb : |b - B4 * z ^ 4| * z ≤ lo d.B 4 * z ^ 4 := ev_lead d.B F.hB hz
  have hLc : (d.L : ℝ) = 2 * A4 * Yt + B4 * d.N := by simp only [L, A4, Yt, B4]; push_cast; ring
  have ex : d.N * (2 * a * d.yv z + b) - d.L * z ^ 4 =
      2 * (a - A4 * z ^ 4) * Ny + 2 * A4 * z ^ 4 * (Ny - Yt) + d.N * (b - B4 * z ^ 4) := by
    rw [hLc]; simp only [Ny]; ring
  rw [ex]
  have z4 : 0 ≤ z ^ 4 := by positivity
  have t1 : |2 * (a - A4 * z ^ 4) * Ny| * z ≤
      2 * lo d.A 4 * (|Yt| + lo d.Y d.J) * z ^ 4 := by
    rw [abs_mul, abs_mul, abs_two]
    have := abs_nonneg Ny; have := abs_nonneg (a - A4 * z ^ 4); have := lo_nonneg d.A 4
    calc 2 * |a - A4 * z ^ 4| * |Ny| * z = 2 * (|a - A4 * z ^ 4| * z) * |Ny| := by ring
      _ ≤ 2 * (lo d.A 4 * z ^ 4) * (|Yt| + lo d.Y d.J) := by gcongr
      _ = _ := by ring
  have t2 : |2 * A4 * z ^ 4 * (Ny - Yt)| * z ≤ 2 * |A4| * lo d.Y d.J * z ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg z4]
    have := abs_nonneg A4
    calc 2 * |A4| * z ^ 4 * |Ny - Yt| * z = 2 * |A4| * z ^ 4 * (|Ny - Yt| * z) := by ring
      _ ≤ 2 * |A4| * z ^ 4 * lo d.Y d.J := by gcongr
      _ = _ := by ring
  have t3 : |(d.N : ℝ) * (b - B4 * z ^ 4)| * z ≤ d.N * lo d.B 4 * z ^ 4 := by
    rw [abs_mul, abs_of_pos hN, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hN.le
  have tri := abs_add_three (2 * (a - A4 * z ^ 4) * Ny) (2 * A4 * z ^ 4 * (Ny - Yt))
    ((d.N : ℝ) * (b - B4 * z ^ 4))
  have tri' := mul_le_mul_of_nonneg_right tri z0.le
  unfold K1
  nlinarith

/-- Past the threshold, `|F'(y)| ≥ |L| X₀^4 / (2N) ≥ X₀^4 / (2N)`. -/
theorem deriv_lower (F : d.Facts) {z : ℝ} (hz : d.Rth < z) :
    z ^ 4 / (2 * d.N) ≤ |2 * peval d.A z * d.yv z + peval d.B z| := by
  obtain ⟨R1, -, -, -, -, R6⟩ := Rth_parts F hz
  have z1 : 1 ≤ z := R6.le
  have z0 : 0 < z := by linarith
  have hN := Npos F
  have h := deriv_err F z1
  set δ := 2 * peval d.A z * d.yv z + peval d.B z
  have hL1 : (1 : ℝ) ≤ |(d.L : ℝ)| := by
    have := F.hL
    have : (1 : ℤ) ≤ |d.L| := Int.one_le_abs this
    exact_mod_cast this
  have z4 : 0 < z ^ 4 := by positivity
  have hX : |d.N * δ - d.L * z ^ 4| ≤ z ^ 4 / 2 := by
    have : |d.N * δ - d.L * z ^ 4| * z ≤ z ^ 4 / 2 * z := by
      have := mul_le_mul_of_nonneg_right R1.le z4.le
      nlinarith
    exact le_of_mul_le_mul_right this z0
  have h1 : z ^ 4 / 2 ≤ |(d.N : ℝ) * δ| := by
    have := abs_sub_abs_le_abs_sub ((d.L : ℝ) * z ^ 4) ((d.N : ℝ) * δ)
    rw [abs_sub_comm] at this
    rw [abs_mul (d.L : ℝ), abs_of_pos z4] at this
    nlinarith
  rw [abs_mul, abs_of_pos hN] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Past the threshold, `F` has a root `α` with `|y − α| X₀^M ≤ 4 e N`. -/
theorem root_at (F : d.Facts) {z : ℝ} (hz : d.Rth < z) :
    ∃ α : ℝ, peval d.A z * α ^ 2 + peval d.B z * α + peval d.C z = 0 ∧
      |d.yv z - α| * z ^ d.M ≤ 4 * d.e * d.N := by
  obtain ⟨-, R2, -, -, -, R6⟩ := Rth_parts F hz
  have z1 : 1 ≤ z := R6.le
  have z0 : 0 < z := by linarith
  have hN := Npos F
  have he := e_nonneg d
  set y := d.yv z
  set a := peval d.A z
  set b := peval d.B z
  set c := peval d.C z
  set ε := a * y ^ 2 + b * y + c
  set δ := 2 * a * y + b
  have hε : |ε| * z ^ d.M ≤ d.e * z ^ 4 := form_le F z1
  have hδ : z ^ 4 / (2 * d.N) ≤ |δ| := deriv_lower F hz
  have z4 : 0 < z ^ 4 := by positivity
  have hzM : z ^ 4 ≤ z ^ d.M := pow_le_pow_right₀ z1 F.hM4
  have hε1 : |ε| ≤ d.e := by
    have : |ε| * z ^ 4 ≤ d.e * z ^ 4 :=
      (mul_le_mul_of_nonneg_left hzM (abs_nonneg ε)).trans hε
    exact le_of_mul_le_mul_right this z4
  have hδp : 0 < |δ| := lt_of_lt_of_le (by positivity) hδ
  have hδ0 : δ ≠ 0 := abs_pos.mp hδp
  have ha : |a| ≤ lo d.A 5 * z ^ 4 := ev_le d.A F.hA z1
  have hs : 4 * |a| * |ε| < δ ^ 2 := by
    have hz4 : z ≤ z ^ 4 := le_self_pow₀ z1 (by norm_num)
    have hA5 := lo_nonneg d.A 5
    have e1 : 4 * |a| * |ε| ≤ 4 * (lo d.A 5 * z ^ 4) * d.e := by
      have := abs_nonneg a; have := abs_nonneg ε
      calc 4 * |a| * |ε| ≤ 4 * (lo d.A 5 * z ^ 4) * |ε| := by gcongr
        _ ≤ _ := by gcongr
    have e2 : (z ^ 4 / (2 * d.N)) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (by positivity) hδ 2
    have e3 : 4 * (lo d.A 5 * z ^ 4) * d.e < (z ^ 4 / (2 * d.N)) ^ 2 := by
      have hk : 16 * lo d.A 5 * d.e * (d.N : ℝ) ^ 2 < z ^ 4 := R2.trans_le hz4
      rw [div_pow, lt_div_iff₀ (by positivity)]
      have : 4 * (lo d.A 5 * z ^ 4) * d.e * (2 * d.N) ^ 2 =
          (16 * lo d.A 5 * d.e * (d.N : ℝ) ^ 2) * z ^ 4 := by ring
      rw [this, pow_two (z ^ 4)]
      exact mul_lt_mul_of_pos_right hk z4
    linarith
  have hF : ∀ t, a * (y + t) ^ 2 + b * (y + t) + c = ε + δ * t + a * t ^ 2 := by
    intro t; simp only [ε, δ]; ring
  obtain ⟨α, hα, hdist⟩ := Sharp888.near_root (F := fun Z => a * Z ^ 2 + b * Z + c)
    (by fun_prop) hF hδ0 hs
  refine ⟨α, hα, ?_⟩
  have hd' : |y - α| * |δ| ≤ 2 * |ε| := by
    rw [le_div_iff₀ hδp] at hdist; exact hdist
  have hzMp : 0 < z ^ d.M := pow_pos z0 _
  have k1 : |y - α| * z ^ d.M * (z ^ 4 / (2 * d.N)) ≤ 2 * d.e * z ^ 4 := by
    calc |y - α| * z ^ d.M * (z ^ 4 / (2 * d.N)) ≤ |y - α| * z ^ d.M * |δ| := by
          gcongr
      _ = |y - α| * |δ| * z ^ d.M := by ring
      _ ≤ 2 * |ε| * z ^ d.M := mul_le_mul_of_nonneg_right hd' hzMp.le
      _ = 2 * (|ε| * z ^ d.M) := by ring
      _ ≤ 2 * (d.e * z ^ 4) := by linarith
      _ = 2 * d.e * z ^ 4 := by ring
  have e4 : 2 * d.e * z ^ 4 = 4 * d.e * d.N * (z ^ 4 / (2 * d.N)) := by
    field_simp; ring
  rw [e4] at k1
  exact le_of_mul_le_mul_right k1 (by positivity)

/-- The discriminant identity at an integer point. -/
theorem disc_eval (F : d.Facts) (z : ℤ) :
    pevalZ d.B z ^ 2 - 4 * pevalZ d.A z * pevalZ d.C z = pevalZ d.P z ^ 2 + pevalZ d.R z := by
  have h := peval_allzero d.disc F.hdisc (z : ℝ)
  simp only [disc, peval_psub, peval_padd, peval_psmul, peval_pmul] at h
  simp only [peval_intCast] at h
  have : ((pevalZ d.B z ^ 2 - 4 * pevalZ d.A z * pevalZ d.C z : ℤ) : ℝ) =
      ((pevalZ d.P z ^ 2 + pevalZ d.R z : ℤ) : ℝ) := by
    push_cast; linear_combination h
  exact_mod_cast this

/-- Past the threshold the discriminant is not a square. -/
theorem nonsquare_at (F : d.Facts) {z : ℤ} (hz : d.Rth < z) :
    ¬ IsSquare (pevalZ d.B z ^ 2 - 4 * pevalZ d.A z * pevalZ d.C z) := by
  obtain ⟨-, -, R3, R4, -, R6⟩ := Rth_parts F hz
  set x : ℝ := (z : ℝ)
  have z1 : 1 ≤ x := R6.le
  have z0 : 0 < x := by linarith
  rw [disc_eval F]
  set Pz := pevalZ d.P z
  set Rz := pevalZ d.R z
  have hP : (Pz : ℝ) = peval d.P x := (peval_intCast _ _).symm
  have hR : (Rz : ℝ) = peval d.R x := (peval_intCast _ _).symm
  have z3 : 1 ≤ x ^ 3 := one_le_pow₀ z1
  have ex4 : x ^ 4 = x * x ^ 3 := by ring
  -- P(z) ≥ z^4 − sP z^3
  have hPl : x ^ 4 - lo d.P 4 * x ^ 3 ≤ Pz := by
    have h := ev_lead d.P F.hP z1
    have hP1 : (1 : ℝ) ≤ (d.P.getD 4 0 : ℝ) := by exact_mod_cast F.hP1
    have h' : |peval d.P x - (d.P.getD 4 0 : ℝ) * x ^ 4| ≤ lo d.P 4 * x ^ 3 := by
      have : |peval d.P x - (d.P.getD 4 0 : ℝ) * x ^ 4| * x ≤ lo d.P 4 * x ^ 3 * x := by
        rw [show lo d.P 4 * x ^ 3 * x = lo d.P 4 * x ^ 4 by ring]; exact h
      exact le_of_mul_le_mul_right this z0
    have := neg_abs_le (peval d.P x - (d.P.getD 4 0 : ℝ) * x ^ 4)
    have : x ^ 4 ≤ (d.P.getD 4 0 : ℝ) * x ^ 4 :=
      le_mul_of_one_le_left (by positivity) hP1
    rw [hP]; linarith
  -- R(z) has the sign of its leading coefficient
  have hRs := lead_sign d.R F.hRd z1 R3
  have hR0 : d.R.getD d.dR 0 < 0 ∨ 0 < d.R.getD d.dR 0 := by have := F.hR0; omega
  -- |R(z)| ≤ SR z^3
  have hRu : |(Rz : ℝ)| ≤ lo d.R 4 * x ^ 3 := by rw [hR]; exact ev_le d.R F.hR4 z1
  have hSR := lo_nonneg d.R 4
  have hsP := lo_nonneg d.P 4
  have hgap : (x - lo d.P 4) * x ^ 3 ≥ 1 := by nlinarith
  have hn1 : (1 : ℤ) ≤ Pz := by
    have : (1 : ℝ) ≤ Pz := by nlinarith
    exact_mod_cast this
  have hlow : |(Rz : ℝ)| < 2 * Pz - 1 := by nlinarith
  rcases hR0 with hneg | hpos
  · have hRn : (Rz : ℝ) < 0 := by rw [hR]; exact hRs.1 hneg
    rw [abs_of_neg hRn] at hlow
    apply Sharp888.not_square_between (n := Pz) hn1
    · have : ((Pz - 1) ^ 2 : ℝ) < (Pz : ℝ) ^ 2 + Rz := by nlinarith
      exact_mod_cast this
    · have : ((Pz : ℝ) ^ 2 + Rz : ℝ) < (Pz : ℝ) ^ 2 := by linarith
      exact_mod_cast this
  · have hRp : 0 < (Rz : ℝ) := by rw [hR]; exact hRs.2 hpos
    rw [abs_of_pos hRp] at hlow
    apply Sharp888.not_square_between (n := Pz + 1) (by omega)
    · have : (((Pz + 1) - 1) ^ 2 : ℝ) < (Pz : ℝ) ^ 2 + Rz := by nlinarith
      exact_mod_cast this
    · have : ((Pz : ℝ) ^ 2 + Rz : ℝ) < ((Pz : ℝ) + 1) ^ 2 := by nlinarith
      exact_mod_cast this

/-- The height is `≥ z^4` and `≤ (SA + SB + SC) z^4`. -/
theorem height_at (F : d.Facts) {z : ℝ} (hz : d.Rth < z) :
    z ^ 4 ≤ max (max |peval d.A z| |peval d.B z|) |peval d.C z| ∧
      max (max |peval d.A z| |peval d.B z|) |peval d.C z| ≤
        (lo d.A 5 + lo d.B 5 + lo d.C 5) * z ^ 4 := by
  obtain ⟨-, -, -, -, R5, R6⟩ := Rth_parts F hz
  have z1 : 1 ≤ z := R6.le
  have z0 : 0 < z := by linarith
  have ha := ev_le d.A F.hA z1
  have hb := ev_le d.B F.hB z1
  have hc := ev_le d.C F.hC z1
  have := lo_nonneg d.A 5; have := lo_nonneg d.B 5; have := lo_nonneg d.C 5
  have z4 : 0 < z ^ 4 := by positivity
  refine ⟨?_, max_le (max_le ?_ ?_) ?_⟩
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    have h := ev_lead d.B F.hB z1
    have hB2 : (2 : ℝ) ≤ |(d.B.getD 4 0 : ℝ)| := by
      have := F.hB2; rw [← Int.cast_abs]; exact_mod_cast this
    have h1 := abs_sub_abs_le_abs_sub ((d.B.getD 4 0 : ℝ) * z ^ 4) (peval d.B z)
    rw [abs_sub_comm, abs_mul, abs_of_pos z4] at h1
    have h2 : 2 * z ^ 4 ≤ |(d.B.getD 4 0 : ℝ)| * z ^ 4 := mul_le_mul_of_nonneg_right hB2 z4.le
    have h3 : |peval d.B z - (d.B.getD 4 0 : ℝ) * z ^ 4| * z ≤ z * z ^ 4 := by
      have := mul_le_mul_of_nonneg_right R5.le z4.le; linarith
    have h4 : |peval d.B z - (d.B.getD 4 0 : ℝ) * z ^ 4| ≤ z ^ 4 := by
      rw [mul_comm z] at h3; exact le_of_mul_le_mul_right h3 z0
    linarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Sharpness**: an anchor passing `check` attains exponent `M/4` at every large integer
scale. -/
theorem sharp (h : d.check = true) : ∃ K > 0, ∃ z₀ : ℝ, ∀ z : ℤ, z₀ < z →
    ∃ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) ∧ ∃ α : ℝ, (a : ℝ) * α ^ 2 + b * α + c = 0 ∧
      (z : ℝ) ^ 4 ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| ∧
      |d.yv z - α| ^ 4 ≤ K / (max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)|) ^ d.M := by
  have F := d.facts h
  set Hc : ℝ := lo d.A 5 + lo d.B 5 + lo d.C 5 + 1
  have Hc0 : 0 < Hc := by
    have := lo_nonneg d.A 5; have := lo_nonneg d.B 5; have := lo_nonneg d.C 5
    simp only [Hc]; linarith
  set K0 : ℝ := 4 * d.e * d.N + 1
  have K00 : 0 < K0 := by
    have := e_nonneg d; have := Npos F; simp only [K0]; positivity
  refine ⟨K0 ^ 4 * Hc ^ d.M, by positivity, d.Rth, fun z hz => ?_⟩
  obtain ⟨-, -, -, -, -, R6⟩ := Rth_parts F hz
  have z0 : (0 : ℝ) < z := by linarith
  refine ⟨pevalZ d.A z, pevalZ d.B z, pevalZ d.C z, nonsquare_at F hz, ?_⟩
  simp only [← peval_intCast]
  obtain ⟨α, hα, hd⟩ := root_at F hz
  obtain ⟨hlo, hhi⟩ := height_at F hz
  refine ⟨α, hα, hlo, ?_⟩
  set H := max (max |peval d.A z| |peval d.B z|) |peval d.C z|
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hlo
  have hHu : H ≤ Hc * (z : ℝ) ^ 4 := hhi.trans (by
    have : (0 : ℝ) ≤ (z : ℝ) ^ 4 := by positivity
    nlinarith)
  have hd' : |d.yv z - α| * (z : ℝ) ^ d.M ≤ K0 := by simp only [K0]; linarith
  rw [le_div_iff₀ (pow_pos hH0 _)]
  have hzM : 0 < (z : ℝ) ^ d.M := pow_pos z0 _
  calc |d.yv z - α| ^ 4 * H ^ d.M ≤ |d.yv z - α| ^ 4 * (Hc * (z : ℝ) ^ 4) ^ d.M := by
        gcongr
    _ = (|d.yv z - α| * (z : ℝ) ^ d.M) ^ 4 * Hc ^ d.M := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 4 d.M]; ring
    _ ≤ K0 ^ 4 * Hc ^ d.M := by gcongr

/-- **Sharpness along a walk**: if `walk p = y(2^(13p))`, the anchor attains exponent `M/4` at
every large scale `I = 52 p`, with height `H ≥ 2^I`. -/
theorem sharp_walk (h : d.check = true) (walk : ℕ → ℝ)
    (hw : ∀ p, walk p = d.yv ((2 : ℝ) ^ (13 * p))) :
    ∃ K > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∃ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) ∧
      ∃ α : ℝ, (a : ℝ) * α ^ 2 + b * α + c = 0 ∧
      (2 : ℝ) ^ (52 * p) ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| ∧
      |walk p - α| ^ 4 ≤ K / (max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)|) ^ d.M := by
  obtain ⟨K, K0, z₀, hz⟩ := sharp h
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt z₀ (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, K0, p₀, fun p hp => ?_⟩
  have hzz : (((2 : ℤ) ^ (13 * p) : ℤ) : ℝ) = (2 : ℝ) ^ (13 * p) := by push_cast; rfl
  have hlt : z₀ < (((2 : ℤ) ^ (13 * p) : ℤ) : ℝ) := by
    rw [hzz]; exact hp₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨a, b, c, hns, α, hα, hlo, hd⟩ := hz _ hlt
  refine ⟨a, b, c, hns, α, hα, ?_, ?_⟩
  · rw [hzz, ← pow_mul] at hlo
    rwa [show 52 * p = 13 * p * 4 by ring]
  · rw [hw p, ← hzz]; exact hd

/-- `sharp_walk` at any dyadic scale `X₀ = 2^(s p)`, `s ≥ 1`: height `H ≥ 2^(4 s p)`. -/
theorem sharp_walk_at (h : d.check = true) (s : ℕ) (hs : 1 ≤ s) (walk : ℕ → ℝ)
    (hw : ∀ p, walk p = d.yv ((2 : ℝ) ^ (s * p))) :
    ∃ K > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∃ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) ∧
      ∃ α : ℝ, (a : ℝ) * α ^ 2 + b * α + c = 0 ∧
      (2 : ℝ) ^ (4 * s * p) ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| ∧
      |walk p - α| ^ 4 ≤ K / (max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)|) ^ d.M := by
  obtain ⟨K, K0, z₀, hz⟩ := sharp h
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt z₀ (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, K0, p₀, fun p hp => ?_⟩
  have hzz : (((2 : ℤ) ^ (s * p) : ℤ) : ℝ) = (2 : ℝ) ^ (s * p) := by push_cast; rfl
  have hsp : p₀ ≤ s * p := le_trans hp (Nat.le_mul_of_pos_left p hs)
  have hlt : z₀ < (((2 : ℤ) ^ (s * p) : ℤ) : ℝ) := by
    rw [hzz]; exact hp₀.trans_le (pow_le_pow_right₀ (by norm_num) hsp)
  obtain ⟨a, b, c, hns, α, hα, hlo, hd⟩ := hz _ hlt
  refine ⟨a, b, c, hns, α, hα, ?_, ?_⟩
  · rw [hzz, ← pow_mul] at hlo
    rwa [show 4 * s * p = s * p * 4 by ring]
  · rw [hw p, ← hzz]; exact hd

end Data

end NormalNumbers.SqrtTwoRoutes.SharpGeneric
