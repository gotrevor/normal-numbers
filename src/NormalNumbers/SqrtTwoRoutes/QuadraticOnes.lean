/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadraticPair

/-!
# Ones of every quadratic irrational, by integer carries on digit gaps; both conjugates 🧮

Formalized in finite form.  Fix an irrational
`y ∈ [0, 1)` with `a y² + b y + c = 0`, integers `a > 0`, `b`, `c` (no sign condition on the
root).  Write `θ m = fract (2^m y)` (`orb y m`), `Y m = ⌊2^m y⌋`, `dg y k` the digits.

* `sq_split`: `2^R y² = P R + Q R` with the integer `P R = Σ_{k<R} dg k · Y (R-1-k)` and
  `Q R = Σ_{k<R} dg k · θ (R-1-k) + θ R · y ≥ 0` (finite, from `2^m y = Y m + θ m`).
* `Tint R = -(a P R + b Y R + c 2^R) ∈ ℤ` equals `a Q R + b θ R` (`Tint_eq`): the integer carry.
* **`gap`** (elementary Liouville): some digit in `[h, 2h + G)` is one, `G = 3a + |b|`.
  `E = a Y_h² + b 2^h Y_h + c 4^h` is a nonzero integer (else `y` would be rational), and
  `E = -θ_h (2a Y_h + a θ_h + b 2^h)`, so `θ_h ≥ 1/(G 2^h)`.
* **`witness`**: if `k < R` is a one, `[R, t)` has no ones, and `(R - 1 - k) + C₀ ≤ t - R`
  (`C₀ = G + |b|`), then `Tint R ≥ 1`.  The quadratic term `a θ_(R-1-k)` (the pair at `k`) beats
  the linear tail `|b| θ_R < |b| 2^(R-t)`, using `gap` at `h = R - 1 - k`.
* `sum_Q_le`: `Σ_{R<N} (a Q R + |b| θ R) ≤ a (S+1)² + |b| (S+1)`, `S = onesCount y N`
  (`sum_theta`: `Σ_{m<N} θ m + θ 0 = S + θ N`; a swapped double sum).
* Counting: every `R < N` is a witness (first half of its gap), or before the first one (`< G`),
  or within `C₀` of the next one (`≤ C₀ (S + C₀)`), or is matched injectively to a witness in its
  own gap by `R ↦ k + (t - R) + 1 - C₀`.
* **`quadratic_ones`** (explicit, every `N`):
  `N ≤ 2 (a (S+1)² + |b| (S+1)) + G + C₀ (S + C₀)`.
* **`quadratic_pair`** (either conjugate): for an irrational real root `x` of an integer quadratic
  with positive leading coefficient, `N ≤ K (1 + B(N))²` for every `N`, with `B(N) = hits x N`
  the starts `n < N` of `11` in `x` or `3x`; `quadratic_pair_sqrt`: `κ √N ≤ B(N)` eventually.
* `quadratic_ones_sqrt`: `κ √N ≤ onesCount y N` eventually; **`bbcpOnes_two`**: the `d = 2`
  instance of the cited `OnesTransfer.BBCPOnes` (rational coefficients, degree `≤ 2`), proved.

Weight.  This is a formal proof of the classical quadratic digit-sum bound (ones of a quadratic
irrational `≳ √N`, the degree-two case of Bailey-Borwein-Crandall-Pomerance), by an elementary
integer-carry argument; the bound itself is not new.  It removes the orientation restriction of
`QuadraticPair.upper_quadratic_pair`: both conjugates now carry `Ω(√N)` starts of `11` in the
fixed pair `{x, 3x}`.  Nothing is said about adjacency in `x` alone.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadraticOnes

open NormalNumbers TriplePin TwoFrequency WindowedBlock EightBridge OnesTransfer QuadraticPair
open NormalNumbers.SqrtTwoRoutes.PairSqrtCount (hits ones3 ones_le_two_hits)
open scoped Classical

/-! ## Digits, codes and tails -/

lemma pow_mul_eq (y : ℝ) (m : ℕ) : (2 : ℝ) ^ m * y = ⌊(2 : ℝ) ^ m * y⌋ + orb y m := by
  unfold orb; rw [Int.floor_add_fract]

lemma orb_zero_of {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : orb y 0 = y := by
  unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self.2 ⟨hy0, hy1⟩]

lemma floor_code {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (m : ℕ) :
    (⌊(2 : ℝ) ^ m * y⌋ : ℝ) = ∑ j ∈ Finset.range m, (2 : ℝ) ^ (m - 1 - j) * dg y j := by
  have h := floor_pow_orb y 0 m
  rw [orb_zero_of hy0 hy1] at h
  rw [h]; push_cast
  apply Finset.sum_congr rfl; intro j _; rw [zero_add]

lemma theta_succ (y : ℝ) (m : ℕ) : 2 * orb y m = dg y m + orb y (m + 1) := by
  have h := floor_pow_orb y m 1
  simp only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, add_zero] at h
  rw [orb_succ]
  have := Int.floor_add_fract (2 * orb y m)
  rw [h] at this; push_cast at this; linarith

lemma orb_small (y : ℝ) (h m : ℕ) (hz : ∀ j < m, dg y (h + j) = 0) : (2 : ℝ) ^ m * orb y h < 1 := by
  have hf := floor_pow_orb y h m
  rw [Finset.sum_eq_zero (fun j hj => by rw [hz j (Finset.mem_range.1 hj)]; simp)] at hf
  have := Int.floor_eq_zero_iff.1 hf
  exact this.2

lemma orb_large (y : ℝ) {h i : ℕ} (hi : h ≤ i) (hd : dg y i = 1) :
    1 ≤ (2 : ℝ) ^ (i - h + 1) * orb y h := by
  have hf := floor_pow_orb y h (i - h + 1)
  have hge : (1 : ℤ) ≤ ∑ j ∈ Finset.range (i - h + 1), (2 : ℤ) ^ (i - h + 1 - 1 - j) * (dg y (h + j) : ℤ) := by
    have hmem : i - h ∈ Finset.range (i - h + 1) := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun j => (2 : ℤ) ^ (i - h + 1 - 1 - j) * (dg y (h + j) : ℤ))
      (fun j _ => by positivity) hmem
    simp only [show i - h + 1 - 1 - (i - h) = 0 by omega, pow_zero, one_mul,
      show h + (i - h) = i by omega, hd, Nat.cast_one] at this
    exact this
  rw [← hf] at hge
  have := Int.floor_le ((2 : ℝ) ^ (i - h + 1) * orb y h)
  have h1 : ((1 : ℤ) : ℝ) ≤ (⌊(2 : ℝ) ^ (i - h + 1) * orb y h⌋ : ℝ) := by exact_mod_cast hge
  push_cast at h1; linarith

lemma onesCount_sum (y : ℝ) (N : ℕ) : (onesCount y N : ℝ) = ∑ m ∈ Finset.range N, (dg y m : ℝ) := by
  unfold onesCount
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl; intro m _
  have := dg_le y m
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]

/-- `Σ_{m<N} θ m + θ 0 = S(N) + θ N`. -/
lemma sum_theta (y : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, orb y m + orb y 0 = (onesCount y N : ℝ) + orb y N := by
  rw [onesCount_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := theta_succ y N
    linarith

/-! ## The setting -/

variable {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hirr : Irrational y) {a b c : ℤ} (ha : 0 < a)
  (hpoly : (a : ℝ) * y ^ 2 + b * y + c = 0)

/-- `G = 3a + |b|`. -/
def cG (a b : ℤ) : ℕ := 3 * a.toNat + b.natAbs

/-- `C₀ = G + |b|`. -/
def cC0 (a b : ℤ) : ℕ := cG a b + b.natAbs

lemma cG_real (ha : 0 < a) : ((cG a b : ℕ) : ℝ) = 3 * (a : ℝ) + |(b : ℝ)| := by
  unfold cG; push_cast
  rw [show ((a.toNat : ℕ) : ℝ) = (a : ℝ) by exact_mod_cast Int.toNat_of_nonneg ha.le]
  rw [Nat.cast_natAbs, Int.cast_abs]

include hy0 hy1 hirr ha hpoly in
/-- **Elementary Liouville**: a one in every window `[h, 2h + G)`. -/
theorem gap (h : ℕ) : ∃ i, h ≤ i ∧ i < 2 * h + cG a b ∧ dg y i = 1 := by
  by_contra hno
  push Not at hno
  set G := cG a b
  set m := h + G
  have hz : ∀ j < m, dg y (h + j) = 0 := by
    intro j hj
    have := hno (h + j) (by omega) (by omega)
    have := dg_le y (h + j)
    omega
  have hsmall := orb_small y h m hz
  set Y := ⌊(2 : ℝ) ^ h * y⌋
  set θ := orb y h
  have hY := pow_mul_eq y h
  have hθ0 : 0 ≤ θ := orb_nonneg y h
  have hθ1 : θ < 1 := orb_lt_one y h
  set E : ℤ := a * Y ^ 2 + b * 2 ^ h * Y + c * 4 ^ h
  have hE : (E : ℝ) = -θ * (2 * a * Y + a * θ + b * 2 ^ h) := by
    have h4 : (4 : ℝ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
    simp only [E]; push_cast; rw [h4]
    have e : (2 : ℝ) ^ h * 2 ^ h * (a * y ^ 2 + b * y + c) = 0 := by rw [hpoly, mul_zero]
    have hY' : (2 : ℝ) ^ h * y = Y + θ := hY
    linear_combination e - (a * ((2 : ℝ) ^ h * y + Y + θ) + b * 2 ^ h) * hY'
  have hE0 : E ≠ 0 := by
    intro h0
    have hr : (a : ℝ) * ((Y : ℝ) / 2 ^ h) ^ 2 + b * ((Y : ℝ) / 2 ^ h) + c = 0 := by
      have : (E : ℝ) = 0 := by rw [h0]; simp
      simp only [E] at this; push_cast at this
      have h4 : (4 : ℝ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
      rw [h4] at this
      have hp : (0 : ℝ) < 2 ^ h := by positivity
      field_simp; linear_combination this
    set r := (Y : ℝ) / 2 ^ h
    have hne : y ≠ r := fun e => hirr ⟨(Y : ℚ) / 2 ^ h, by rw [e]; push_cast; rfl⟩
    have hprod : (y - r) * (a * (y + r) + b) = 0 := by linear_combination hpoly - hr
    rcases mul_eq_zero.1 hprod with h1 | h1
    · exact hne (by linarith)
    · apply hirr
      refine ⟨-(b : ℚ) / a - (Y : ℚ) / 2 ^ h, ?_⟩
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      have hyr : y + r = -(b : ℝ) / a := by rw [eq_div_iff haR]; linarith
      push_cast
      have : (Y : ℝ) / 2 ^ h = r := rfl
      rw [this]; linarith
  have hE1 : (1 : ℝ) ≤ |(E : ℝ)| := by
    have : (1 : ℤ) ≤ |E| := Int.one_le_abs hE0
    exact_mod_cast this
  -- `|2aY + aθ + b 2^h| ≤ G 2^h`
  have hp : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hY0 : (0 : ℝ) ≤ Y := by
    have : (0 : ℤ) ≤ Y := Int.floor_nonneg.2 (by positivity)
    exact_mod_cast this
  have hYle : (Y : ℝ) ≤ 2 ^ h := by
    have := Int.floor_le ((2 : ℝ) ^ h * y)
    have : (2 : ℝ) ^ h * y ≤ 2 ^ h := by nlinarith
    linarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbound : |2 * (a : ℝ) * Y + a * θ + b * 2 ^ h| ≤ (G : ℝ) * 2 ^ h := by
    rw [cG_real ha]
    calc |2 * (a : ℝ) * Y + a * θ + b * 2 ^ h|
        ≤ |2 * (a : ℝ) * Y| + |(a : ℝ) * θ| + |(b : ℝ) * 2 ^ h| := abs_add_three _ _ _
      _ = 2 * a * Y + a * θ + |(b : ℝ)| * 2 ^ h := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ h)]
      _ ≤ (3 * a + |(b : ℝ)|) * 2 ^ h := by nlinarith
  have hkey : (1 : ℝ) ≤ θ * ((G : ℝ) * 2 ^ h) := by
    rw [hE, abs_mul, abs_neg, abs_of_nonneg hθ0] at hE1
    exact le_trans hE1 (mul_le_mul_of_nonneg_left hbound hθ0)
  have hm : (2 : ℝ) ^ m = 2 ^ h * 2 ^ G := by rw [pow_add]
  rw [hm] at hsmall
  have hG : (G : ℝ) < 2 ^ G := by exact_mod_cast Nat.lt_two_pow_self
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  -- `2^G ≤ 2^G θ G 2^h = G (2^(h+G) θ) < G`
  have : (2 : ℝ) ^ G ≤ G * (2 ^ h * 2 ^ G * θ) := by nlinarith [pow_pos (two_pos (α := ℝ)) G]
  nlinarith

/-! ## The integer carry -/

/-- `Q R = Σ_{k<R} dg k · θ (R-1-k) + θ R · y`. -/
noncomputable def Q (y : ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range R, (dg y k : ℝ) * orb y (R - 1 - k) + orb y R * y

/-- The integer `P R = Σ_{k<R} dg k · Y (R-1-k)`. -/
noncomputable def P (y : ℝ) (R : ℕ) : ℤ :=
  ∑ k ∈ Finset.range R, (dg y k : ℤ) * ⌊(2 : ℝ) ^ (R - 1 - k) * y⌋

/-- The integer carry `T R = -(a P R + b Y R + c 2^R)`. -/
noncomputable def Tint (y : ℝ) (a b c : ℤ) (R : ℕ) : ℤ :=
  -(a * P y R + b * ⌊(2 : ℝ) ^ R * y⌋ + c * 2 ^ R)

include hy0 hy1 in
lemma sq_split (R : ℕ) : (2 : ℝ) ^ R * y ^ 2 = P y R + Q y R := by
  have h1 : (2 : ℝ) ^ R * y = (∑ k ∈ Finset.range R, (2 : ℝ) ^ (R - 1 - k) * dg y k) + orb y R := by
    rw [← floor_code hy0 hy1]; exact pow_mul_eq y R
  have e : (2 : ℝ) ^ R * y ^ 2 = ((2 : ℝ) ^ R * y) * y := by ring
  rw [e, h1, add_mul, Finset.sum_mul]
  unfold P Q; push_cast
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  have := pow_mul_eq y (R - 1 - k)
  linear_combination (dg y k : ℝ) * this

include hy0 hy1 hpoly in
lemma Tint_eq (R : ℕ) : (Tint y a b c R : ℝ) = a * Q y R + b * orb y R := by
  have hs := sq_split hy0 hy1 R
  have hY := pow_mul_eq y R
  have e : (2 : ℝ) ^ R * ((a : ℝ) * y ^ 2 + b * y + c) = 0 := by rw [hpoly, mul_zero]
  unfold Tint; push_cast
  linear_combination -e + (a : ℝ) * hs + (b : ℝ) * hY

lemma Q_nonneg (y : ℝ) (hy0 : 0 ≤ y) (R : ℕ) : 0 ≤ Q y R := by
  unfold Q
  have := orb_nonneg y R
  have : 0 ≤ ∑ k ∈ Finset.range R, (dg y k : ℝ) * orb y (R - 1 - k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (orb_nonneg y _)
  positivity

lemma Q_ge (y : ℝ) (hy0 : 0 ≤ y) {R k : ℕ} (hk : k < R) (hd : dg y k = 1) :
    orb y (R - 1 - k) ≤ Q y R := by
  unfold Q
  have h1 := Finset.single_le_sum (f := fun k => (dg y k : ℝ) * orb y (R - 1 - k))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (orb_nonneg y _)) (Finset.mem_range.2 hk)
  simp only [hd, Nat.cast_one, one_mul] at h1
  have := mul_nonneg (orb_nonneg y R) hy0
  linarith

/-! ## Witnesses -/

include hy0 hy1 hirr ha hpoly in
/-- **The witness**: a one at `k < R`, no ones in `[R, t)`, and `(R-1-k) + C₀ ≤ t - R` give
`Tint R ≥ 1`. -/
theorem witness {R k t : ℕ} (hk : k < R) (hdk : dg y k = 1) (hRt : R ≤ t)
    (hz : ∀ j, R ≤ j → j < t → dg y j = 0) (hgap : R - 1 - k + cC0 a b ≤ t - R) :
    1 ≤ Tint y a b c R := by
  set h := R - 1 - k
  obtain ⟨i, hi1, hi2, hdi⟩ := gap hy0 hy1 hirr ha hpoly h
  set G := cG a b
  have hθh : 1 ≤ (2 : ℝ) ^ (h + G) * orb y h := by
    have h1 := orb_large y hi1 hdi
    have h2 : (2 : ℝ) ^ (i - h + 1) ≤ 2 ^ (h + G) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [orb_nonneg y h]
  have hθR : (2 : ℝ) ^ (t - R) * orb y R < 1 :=
    orb_small y R (t - R) (fun j hj => hz (R + j) (by omega) (by omega))
  have hQ := Q_ge y hy0 hk hdk
  have hQ0 := Q_nonneg y hy0 R
  have hT := Tint_eq hy0 hy1 hpoly R
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbθ : -(|(b : ℝ)| * orb y R) ≤ b * orb y R := by
    have := neg_abs_le (b : ℝ)
    nlinarith [orb_nonneg y R]
  -- `|b| θ_R 2^(h+G) < 1 ≤ 2^(h+G) Q`
  have hb2 : (|(b : ℝ)|) ≤ 2 ^ b.natAbs := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hpow : (2 : ℝ) ^ (h + G) * 2 ^ b.natAbs ≤ 2 ^ (t - R) := by
    rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num)
    simp only [cC0] at hgap; omega
  have hlin : |(b : ℝ)| * orb y R * 2 ^ (h + G) < 1 := by
    have h0 := orb_nonneg y R
    calc |(b : ℝ)| * orb y R * 2 ^ (h + G) ≤ 2 ^ b.natAbs * orb y R * 2 ^ (h + G) := by
          gcongr
      _ = (2 ^ (h + G) * 2 ^ b.natAbs) * orb y R := by ring
      _ ≤ 2 ^ (t - R) * orb y R := mul_le_mul_of_nonneg_right hpow h0
      _ < 1 := hθR
  have hpos : (0 : ℝ) < Tint y a b c R := by
    rw [hT]
    have h2p : (0 : ℝ) < 2 ^ (h + G) := by positivity
    have : |(b : ℝ)| * orb y R < orb y h := by
      have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlin hθh) h2p
      nlinarith
    nlinarith
  have : (0 : ℤ) < Tint y a b c R := by exact_mod_cast hpos
  omega

/-! ## The upper bound on the positive carries -/

lemma sum_theta_le (y : ℝ) (N : ℕ) : ∑ m ∈ Finset.range N, orb y m ≤ (onesCount y N : ℝ) + 1 := by
  have := sum_theta y N
  have := orb_lt_one y N
  have := orb_nonneg y 0
  linarith

lemma double_le (y : ℝ) (N : ℕ) :
    ∑ R ∈ Finset.range N, ∑ k ∈ Finset.range R, (dg y k : ℝ) * orb y (R - 1 - k) ≤
      (onesCount y N : ℝ) * ((onesCount y N : ℝ) + 1) := by
  rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun k => Finset.Ioo k N)
    (by intro R k; simp only [Finset.mem_range, Finset.mem_Ioo]; omega)]
  have hinner : ∀ k ∈ Finset.range N,
      ∑ R ∈ Finset.Ioo k N, (dg y k : ℝ) * orb y (R - 1 - k) ≤
        (dg y k : ℝ) * ((onesCount y N : ℝ) + 1) := by
    intro k _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hinj : ∀ R₁ ∈ Finset.Ioo k N, ∀ R₂ ∈ Finset.Ioo k N,
        R₁ - 1 - k = R₂ - 1 - k → R₁ = R₂ := by
      intro R₁ h₁ R₂ h₂ e; simp only [Finset.mem_Ioo] at h₁ h₂; omega
    rw [← Finset.sum_image (g := fun R => R - 1 - k) (f := fun m => orb y m) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => orb_nonneg y m)
      (sum_theta_le y N)
    intro m hm
    simp only [Finset.mem_image, Finset.mem_Ioo] at hm
    obtain ⟨R, ⟨h1, h2⟩, rfl⟩ := hm
    simp only [Finset.mem_range]; omega
  calc _ ≤ ∑ k ∈ Finset.range N, (dg y k : ℝ) * ((onesCount y N : ℝ) + 1) :=
        Finset.sum_le_sum hinner
    _ = (onesCount y N : ℝ) * ((onesCount y N : ℝ) + 1) := by
        rw [← Finset.sum_mul, onesCount_sum]

lemma sum_Q_le (y : ℝ) (hy1 : y < 1) (N : ℕ) :
    ∑ R ∈ Finset.range N, Q y R ≤ ((onesCount y N : ℝ) + 1) ^ 2 := by
  unfold Q
  rw [Finset.sum_add_distrib]
  have h1 := double_le y N
  have h2 : ∑ R ∈ Finset.range N, orb y R * y ≤ (onesCount y N : ℝ) + 1 := by
    refine le_trans (Finset.sum_le_sum fun R _ => ?_) (sum_theta_le y N)
    have := orb_nonneg y R
    nlinarith [hy1]
  nlinarith

/-! ## Counting the witnesses -/

section count

include hy0 hy1 hirr ha hpoly

lemma exists_one_ge (R : ℕ) : ∃ t, R ≤ t ∧ dg y t = 1 := by
  obtain ⟨i, hi, -, hd⟩ := gap hy0 hy1 hirr ha hpoly R
  exact ⟨i, hi, hd⟩

end count

/-- The next one at or after `R`. -/
noncomputable def nextOne (y : ℝ) (h : ∀ R, ∃ t, R ≤ t ∧ dg y t = 1) (R : ℕ) : ℕ :=
  Nat.find (h R)

/-- The last one before `R` (meaningful when one exists). -/
noncomputable def prevOne (y : ℝ) (R : ℕ) : ℕ := Nat.findGreatest (fun k => dg y k = 1) (R - 1)

lemma nextOne_spec (y : ℝ) (h : ∀ R, ∃ t, R ≤ t ∧ dg y t = 1) (R : ℕ) :
    R ≤ nextOne y h R ∧ dg y (nextOne y h R) = 1 ∧
      ∀ j, R ≤ j → j < nextOne y h R → dg y j = 0 := by
  refine ⟨(Nat.find_spec (h R)).1, (Nat.find_spec (h R)).2, fun j h1 h2 => ?_⟩
  have := Nat.find_min (h R) h2
  push Not at this
  have := this h1
  have := dg_le y j
  omega

lemma prevOne_spec (y : ℝ) {R k : ℕ} (hk : k < R) (hd : dg y k = 1) :
    prevOne y R < R ∧ k ≤ prevOne y R ∧ dg y (prevOne y R) = 1 ∧
      ∀ j, prevOne y R < j → j < R → dg y j = 0 := by
  unfold prevOne
  refine ⟨by have := Nat.findGreatest_le (P := fun k => dg y k = 1) (R - 1); omega,
    Nat.le_findGreatest (by omega) hd,
    Nat.findGreatest_spec (P := fun k => dg y k = 1) (by omega : k ≤ R - 1) hd,
    fun j h1 h2 => ?_⟩
  have := Nat.findGreatest_is_greatest h1 (by omega : j ≤ R - 1)
  have := dg_le y j
  omega

include hy0 hy1 hirr ha hpoly in
/-- **The count of witnesses.**  With `S = onesCount y N`:
`N ≤ 2 · #{witnesses} + G + C₀ (S + C₀)`, and every witness has `Tint ≥ 1`. -/
theorem count_witnesses (N : ℕ) :
    ∃ Wit : Finset ℕ, Wit ⊆ Finset.range N ∧ (∀ R ∈ Wit, 1 ≤ Tint y a b c R) ∧
      N ≤ 2 * Wit.card + cG a b + cC0 a b * (onesCount y N + cC0 a b) := by
  have hex := exists_one_ge hy0 hy1 hirr ha hpoly
  set C0 := cC0 a b
  set hasPrev : ℕ → Prop := fun R => ∃ k < R, dg y k = 1
  set W' : ℕ → Prop := fun R => hasPrev R ∧ R - 1 - prevOne y R + C0 ≤ nextOne y hex R - R
  set Wit := (Finset.range N).filter W'
  refine ⟨Wit, Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR
    simp only [Wit, Finset.mem_filter] at hR
    obtain ⟨-, ⟨k, hk, hd⟩, hw⟩ := hR
    obtain ⟨hp1, -, hp3, -⟩ := prevOne_spec y hk hd
    obtain ⟨hn1, -, hn3⟩ := nextOne_spec y hex R
    exact witness hy0 hy1 hirr ha hpoly hp1 hp3 hn1 hn3 hw
  -- the four classes
  obtain ⟨f, -, hfG, hf⟩ := gap hy0 hy1 hirr ha hpoly 0
  set Init := (Finset.range N).filter fun R => ¬ hasPrev R
  set Near := (Finset.range N).filter fun R => nextOne y hex R - R < C0
  set Mat := (Finset.range N).filter fun R => hasPrev R ∧ C0 ≤ nextOne y hex R - R ∧ ¬ W' R
  have hcover : Finset.range N ⊆ Wit ∪ Init ∪ Near ∪ Mat := by
    intro R hR
    simp only [Finset.mem_union, Finset.mem_filter, Wit, Init, Near, Mat]
    by_cases h1 : hasPrev R
    · by_cases h2 : W' R
      · exact Or.inl (Or.inl (Or.inl ⟨hR, h2⟩))
      · by_cases h3 : nextOne y hex R - R < C0
        · exact Or.inl (Or.inr ⟨hR, h3⟩)
        · exact Or.inr ⟨hR, h1, by omega, h2⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hR, h1⟩))
  have hInit : Init.card ≤ cG a b := by
    have hsub : Init ⊆ Finset.range (cG a b) := by
      intro R hR
      simp only [Init, Finset.mem_filter, hasPrev] at hR
      simp only [Finset.mem_range]
      by_contra hc
      exact hR.2 ⟨f, by omega, hf⟩
    simpa using Finset.card_le_card hsub
  have hNear : Near.card ≤ C0 * (onesCount y N + C0) := by
    set Ones := (Finset.range (N + C0)).filter fun t => dg y t = 1
    have hmap : ∀ R ∈ Near, (nextOne y hex R, nextOne y hex R - R) ∈ Ones ×ˢ Finset.range C0 := by
      intro R hR
      simp only [Near, Finset.mem_filter, Finset.mem_range] at hR
      obtain ⟨hn1, hn2, -⟩ := nextOne_spec y hex R
      simp only [Finset.mem_product, Ones, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, hn2⟩, hR.2⟩
    have hinj : Set.InjOn (fun R => (nextOne y hex R, nextOne y hex R - R)) Near := by
      intro R₁ h₁ R₂ h₂ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨hn1, -, -⟩ := nextOne_spec y hex R₁
      obtain ⟨hn2, -, -⟩ := nextOne_spec y hex R₂
      omega
    have h1 := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_product, Finset.card_range] at h1
    have h2 : Ones.card ≤ onesCount y N + C0 := by
      have hsub : Ones ⊆ ((Finset.range N).filter fun t => dg y t = 1) ∪ Finset.Ico N (N + C0) := by
        intro t ht
        simp only [Ones, Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        by_cases h : t < N
        · exact Or.inl ⟨h, ht.2⟩
        · exact Or.inr ⟨by omega, ht.1⟩
      calc Ones.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ = onesCount y N + C0 := by rw [Nat.card_Ico]; unfold onesCount; omega
    calc Near.card ≤ Ones.card * C0 := h1
      _ ≤ (onesCount y N + C0) * C0 := Nat.mul_le_mul_right _ h2
      _ = C0 * (onesCount y N + C0) := by ring
  have hMat : Mat.card ≤ Wit.card := by
    set φ : ℕ → ℕ := fun R => prevOne y R + (nextOne y hex R - R) + 1 - C0
    have key : ∀ R ∈ Mat, φ R < R ∧ prevOne y R < φ R ∧ prevOne y (φ R) = prevOne y R ∧ nextOne y hex (φ R) = nextOne y hex R ∧ W' (φ R) := by
      intro R hR
      simp only [Mat, Finset.mem_filter, Finset.mem_range] at hR
      obtain ⟨hRN, ⟨k, hk, hd⟩, hC, hnw⟩ := hR
      obtain ⟨hp1, hp2, hp3, hp4⟩ := prevOne_spec y hk hd
      obtain ⟨hn1, hn2, hn3⟩ := nextOne_spec y hex R
      have hfail : ¬ (R - 1 - prevOne y R + C0 ≤ nextOne y hex R - R) := fun h => hnw ⟨⟨k, hk, hd⟩, h⟩
      have hlt : φ R < R := by simp only [φ]; omega
      have hgt : prevOne y R < φ R := by simp only [φ]; omega
      have hpv : prevOne y (φ R) = prevOne y R := by
        obtain ⟨q1, q2, q3, q4⟩ := prevOne_spec y hgt hp3
        apply le_antisymm _ q2
        by_contra hc; push Not at hc
        have := hp4 (prevOne y (φ R)) hc (by omega)
        omega
      have hnx : nextOne y hex (φ R) = nextOne y hex R := by
        obtain ⟨m1, m2, m3⟩ := nextOne_spec y hex (φ R)
        apply le_antisymm
        · by_contra hc; push Not at hc
          have := m3 (nextOne y hex R) (by omega) hc; omega
        · by_contra hc; push Not at hc
          by_cases hj : nextOne y hex (φ R) < R
          · have := hp4 (nextOne y hex (φ R)) (by omega) hj; omega
          · have := hn3 (nextOne y hex (φ R)) (by omega) hc; omega
      refine ⟨hlt, hgt, hpv, hnx, ⟨prevOne y R, hgt, hp3⟩, ?_⟩
      rw [hpv, hnx]; simp only [φ]; omega
    have hmap : ∀ R ∈ Mat, φ R ∈ Wit := by
      intro R hR
      obtain ⟨h1, -, -, -, h5⟩ := key R hR
      have : R < N := by simp only [Mat, Finset.mem_filter, Finset.mem_range] at hR; exact hR.1
      simp only [Wit, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h5⟩
    have hinj : Set.InjOn φ Mat := by
      intro R₁ h₁ R₂ h₂ e
      obtain ⟨a1, b1, c1, d1, -⟩ := key R₁ h₁
      obtain ⟨a2, b2, c2, d2, -⟩ := key R₂ h₂
      have hp : prevOne y R₁ = prevOne y R₂ := by rw [← c1, ← c2]; exact congrArg (prevOne y) e
      have hn : nextOne y hex R₁ = nextOne y hex R₂ := by rw [← d1, ← d2]; exact congrArg (nextOne y hex) e
      have hC1 : C0 ≤ nextOne y hex R₁ - R₁ := by
        have h₁' := Finset.mem_coe.1 h₁
        simp only [Mat, Finset.mem_filter] at h₁'; exact h₁'.2.2.1
      have hC2 : C0 ≤ nextOne y hex R₂ - R₂ := by
        have h₂' := Finset.mem_coe.1 h₂
        simp only [Mat, Finset.mem_filter] at h₂'; exact h₂'.2.2.1
      have e' : prevOne y R₁ + (nextOne y hex R₁ - R₁) + 1 - C0 = prevOne y R₂ + (nextOne y hex R₂ - R₂) + 1 - C0 := e
      have hr1 := (nextOne_spec y hex R₁).1
      have hr2 := (nextOne_spec y hex R₂).1
      rw [hp, hn] at e'; rw [hn] at hC1 hr1
      generalize prevOne y R₂ = p0 at e'
      generalize nextOne y hex R₂ = n0 at e' hC1 hC2 hr1 hr2
      omega
    exact Finset.card_le_card_of_injOn φ hmap hinj
  have hN : N ≤ (Wit ∪ Init ∪ Near ∪ Mat).card := by
    simpa using Finset.card_le_card hcover
  have hu : (Wit ∪ Init ∪ Near ∪ Mat).card ≤ Wit.card + Init.card + Near.card + Mat.card := by
    calc _ ≤ (Wit ∪ Init ∪ Near).card + Mat.card := Finset.card_union_le _ _
      _ ≤ (Wit ∪ Init).card + Near.card + Mat.card := by
          have := Finset.card_union_le (Wit ∪ Init) Near; omega
      _ ≤ _ := by have := Finset.card_union_le Wit Init; omega
  omega

/-! ## The digit-sum bound -/

include hy0 hy1 hirr ha hpoly in
/-- **Ones of a quadratic irrational, every prefix** (no orientation): with `S = onesCount y N`,
`N ≤ 2 (a (S+1)² + |b| (S+1)) + G + C₀ (S + C₀)`. -/
theorem quadratic_ones (N : ℕ) :
    (N : ℝ) ≤ 2 * ((a : ℝ) * ((onesCount y N : ℝ) + 1) ^ 2 + |(b : ℝ)| * ((onesCount y N : ℝ) + 1)) +
      cG a b + cC0 a b * ((onesCount y N : ℝ) + cC0 a b) := by
  obtain ⟨Wit, hsub, hone, hN⟩ := count_witnesses hy0 hy1 hirr ha hpoly N
  set S : ℝ := ((onesCount y N : ℕ) : ℝ)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hW : (Wit.card : ℝ) ≤ (a : ℝ) * (S + 1) ^ 2 + |(b : ℝ)| * (S + 1) := by
    calc (Wit.card : ℝ) = ∑ R ∈ Wit, (1 : ℝ) := by simp
      _ ≤ ∑ R ∈ Wit, (Tint y a b c R : ℝ) := Finset.sum_le_sum fun R hR => by
          exact_mod_cast hone R hR
      _ ≤ ∑ R ∈ Wit, ((a : ℝ) * Q y R + |(b : ℝ)| * orb y R) := Finset.sum_le_sum fun R _ => by
          rw [Tint_eq hy0 hy1 hpoly]
          have := le_abs_self (b : ℝ)
          nlinarith [orb_nonneg y R]
      _ ≤ ∑ R ∈ Finset.range N, ((a : ℝ) * Q y R + |(b : ℝ)| * orb y R) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ => by
            have := Q_nonneg y hy0 R
            have := orb_nonneg y R
            positivity
      _ = (a : ℝ) * ∑ R ∈ Finset.range N, Q y R + |(b : ℝ)| * ∑ R ∈ Finset.range N, orb y R := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (a : ℝ) * (S + 1) ^ 2 + |(b : ℝ)| * (S + 1) := by
          have h1 := sum_Q_le y hy1 N
          have h2 := sum_theta_le y N
          have := abs_nonneg (b : ℝ)
          gcongr
  have hNr : (N : ℝ) ≤ 2 * Wit.card + cG a b + cC0 a b * (S + cC0 a b) := by
    have : ((N : ℕ) : ℝ) ≤ ((2 * Wit.card + cG a b + cC0 a b * (onesCount y N + cC0 a b) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at this; exact this
  linarith

/-! ## Both conjugates: `11` in `x` or `3x` -/

/-- **`Ω(√N)` starts of `11` in `x` or `3x` for EVERY irrational root of an integer quadratic**
(either conjugate): there is `K` with `N ≤ K (1 + B(N))²` for every `N`. -/
theorem quadratic_pair (a b c : ℤ) (ha : 0 < a) {x : ℝ} (hx : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (N : ℝ) ≤ K * (1 + hits x N) ^ 2 := by
  set z := 3 * x
  set m := ⌊z⌋
  set yv := Int.fract z
  have hz : Irrational z := by
    have := hx.natCast_mul (m := 3) (by norm_num); simpa [z] using this
  have hyi : Irrational yv := by simp only [yv, Int.fract]; exact hz.sub_intCast _
  set b' : ℤ := 2 * a * m + 3 * b
  set c' : ℤ := a * m ^ 2 + 3 * b * m + 9 * c
  have hpoly : (a : ℝ) * yv ^ 2 + b' * yv + c' = 0 := by
    have hzy : z = yv + m := by simp only [yv, m]; rw [Int.fract_add_floor]
    simp only [b', c']; push_cast
    have : (a : ℝ) * z ^ 2 + 3 * b * z + 9 * c = 0 := by
      simp only [z]; linear_combination 9 * hroot
    rw [hzy] at this; linear_combination this
  set S0 : ℝ := 2 * (a : ℝ) + 2 * |(b' : ℝ)| + cG a b' + (cC0 a b' : ℝ) * cC0 a b'
  have hK : ∀ N : ℕ, (N : ℝ) ≤ (S0 + 8 * a + 8 * |(b' : ℝ)| + 2 * cC0 a b' + 32 * a) *
      (1 + hits x N) ^ 2 := by
    intro N
    have h := quadratic_ones (Int.fract_nonneg z) (Int.fract_lt_one z) hyi ha hpoly N
    have hS : (onesCount yv N : ℝ) ≤ 2 * hits x N + 2 := by
      have h1 : onesCount yv N = onesCount z N := onesCount_fract z N
      have h2 := ones_le_two_hits x N
      rw [ones3_eq] at h2
      rw [h1]; exact_mod_cast h2
    set S : ℝ := ((onesCount yv N : ℕ) : ℝ)
    set B : ℝ := ((hits x N : ℕ) : ℝ)
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hb0 := abs_nonneg (b' : ℝ)
    have hC : (0 : ℝ) ≤ cC0 a b' := Nat.cast_nonneg _
    have hG : (0 : ℝ) ≤ cG a b' := Nat.cast_nonneg _
    -- `S + 1 ≤ 3 (1 + B)`
    have hS1 : S + 1 ≤ 3 * (1 + B) := by linarith
    have hsq : (S + 1) ^ 2 ≤ 9 * (1 + B) ^ 2 := by nlinarith
    have h1B : (1 : ℝ) ≤ (1 + B) ^ 2 := by nlinarith
    have h1B' : 1 + B ≤ (1 + B) ^ 2 := by nlinarith
    calc (N : ℝ) ≤ _ := h
      _ ≤ (S0 + 8 * a + 8 * |(b' : ℝ)| + 2 * cC0 a b' + 32 * a) * (1 + B) ^ 2 := by
          simp only [S0]; nlinarith
  refine ⟨S0 + 8 * a + 8 * |(b' : ℝ)| + 2 * cC0 a b' + 32 * a, ?_, hK⟩
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have : (0 : ℝ) ≤ S0 := by simp only [S0]; positivity
  positivity

/-- **`κ √N ≤ B(N)` eventually**, for either conjugate. -/
theorem quadratic_pair_sqrt (a b c : ℤ) (ha : 0 < a) {x : ℝ} (hx : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ hits x N := by
  obtain ⟨K, hK, H⟩ := quadratic_pair a b c ha hx hroot
  refine ⟨1 / (2 * Real.sqrt K), by positivity, ⌈4 * K⌉₊, fun N hN => ?_⟩
  have h := H N
  set B : ℝ := ((hits x N : ℕ) : ℝ)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hsK := Real.sqrt_pos.2 hK
  -- `√N ≤ √K (1 + B)`
  have h1 : Real.sqrt N ≤ Real.sqrt K * (1 + B) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + B), ← Real.sqrt_mul hK.le]
    exact Real.sqrt_le_sqrt h
  -- `2 √K ≤ √N`
  have h2 : 2 * Real.sqrt K ≤ Real.sqrt N := by
    have hN' : 4 * K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    rw [show 2 * Real.sqrt K = Real.sqrt (4 * K) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hN'
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The degree-two instance of `OnesTransfer.BBCPOnes`, proved -/

/-- From `N ≤ K (1 + f N)²` for every `N` to `κ √N ≤ f N` eventually. -/
lemma sqrt_of_sq_bound {f : ℕ → ℕ} {K : ℝ} (hK : 0 < K)
    (H : ∀ N : ℕ, (N : ℝ) ≤ K * (1 + (f N : ℝ)) ^ 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ f N := by
  refine ⟨1 / (2 * Real.sqrt K), by positivity, ⌈4 * K⌉₊, fun N hN => ?_⟩
  have h := H N
  set B : ℝ := ((f N : ℕ) : ℝ)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hsK := Real.sqrt_pos.2 hK
  have h1 : Real.sqrt N ≤ Real.sqrt K * (1 + B) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + B), ← Real.sqrt_mul hK.le]
    exact Real.sqrt_le_sqrt h
  have h2 : 2 * Real.sqrt K ≤ Real.sqrt N := by
    have hN' : 4 * K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    rw [show 2 * Real.sqrt K = Real.sqrt (4 * K) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hN'
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

include hy0 hy1 hirr ha hpoly in
/-- **`κ √N ≤ onesCount y N` eventually** (no orientation). -/
theorem quadratic_ones_sqrt :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ onesCount y N := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 := abs_nonneg (b : ℝ)
  have hC : (0 : ℝ) ≤ cC0 a b := Nat.cast_nonneg _
  have hG : (0 : ℝ) ≤ cG a b := Nat.cast_nonneg _
  have hC2 : (0 : ℝ) ≤ (cC0 a b : ℝ) ^ 2 := sq_nonneg _
  refine sqrt_of_sq_bound (f := onesCount y)
    (K := 2 * a + 2 * |(b : ℝ)| + cG a b + cC0 a b + (cC0 a b : ℝ) ^ 2 + 1) (by linarith) fun N => ?_
  have h := quadratic_ones hy0 hy1 hirr ha hpoly N
  set S : ℝ := ((onesCount y N : ℕ) : ℝ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (1 + S) ^ 2 := by nlinarith
  have h2 : S + 1 ≤ (1 + S) ^ 2 := by nlinarith
  have e1 := mul_le_mul_of_nonneg_left h2 hb0
  have e2 := mul_le_mul_of_nonneg_left h1 hG
  have e3 := mul_le_mul_of_nonneg_left h2 hC
  have e4 := mul_le_mul_of_nonneg_left h1 hC2
  have e5 := mul_le_mul_of_nonneg_left h1 zero_le_one
  calc (N : ℝ) ≤ _ := h
    _ ≤ _ := by nlinarith

open Polynomial in
/-- **The degree-two instance of `BBCPOnes`, proved** (no literature input): an irrational
`ξ ∈ (0, 1)` that is a root of a nonzero rational polynomial of degree `≤ 2` has
`c N^(1/2) ≤ onesCount ξ N` for all large `N`.  This is `OnesTransfer.BBCPOnes` at `d = 2`. -/
theorem bbcpOnes_two (ξ : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1) (hirr : Irrational ξ) (p : ℚ[X])
    (hp : p ≠ 0) (hd : p.natDegree ≤ 2) (hroot : aeval ξ p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) ≤ onesCount ξ N := by
  have hsum := aeval_eq_sum_range' (p := p) (n := 3) (by omega) ξ
  rw [hroot] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Rat.smul_def, mul_one] at hsum
  set q0 := p.coeff 0
  set q1 := p.coeff 1
  set q2 := p.coeff 2
  have hq2 : q2 ≠ 0 := by
    intro e2
    rw [e2] at hsum; push_cast at hsum
    by_cases e1 : q1 = 0
    · rw [e1] at hsum; push_cast at hsum
      have e0 : q0 = 0 := by exact_mod_cast (by linarith : (q0 : ℝ) = 0)
      apply hp; ext n
      match n with
      | 0 => simpa using e0
      | 1 => simpa using e1
      | 2 => simpa using e2
      | n + 3 => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
    · apply hirr
      refine ⟨-q0 / q1, ?_⟩
      have : (q1 : ℝ) ≠ 0 := by exact_mod_cast e1
      push_cast; field_simp; linarith
  -- clear denominators
  have hd0 : (q0.den : ℝ) ≠ 0 := by exact_mod_cast q0.den_nz
  have hd1 : (q1.den : ℝ) ≠ 0 := by exact_mod_cast q1.den_nz
  have hd2 : (q2.den : ℝ) ≠ 0 := by exact_mod_cast q2.den_nz
  set D : ℤ := q0.den * q1.den * q2.den
  set A0 : ℤ := q0.num * q1.den * q2.den
  set A1 : ℤ := q1.num * q0.den * q2.den
  set A2 : ℤ := q2.num * q0.den * q1.den
  have cast_q : ∀ q : ℚ, (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := fun q => Rat.cast_def q
  have hrel : (A2 : ℝ) * ξ ^ 2 + A1 * ξ + A0 = 0 := by
    have e : (A2 : ℝ) * ξ ^ 2 + A1 * ξ + A0 = D * ((q0 : ℝ) + q1 * ξ + q2 * ξ ^ 2) := by
      simp only [A0, A1, A2, D]; push_cast
      rw [cast_q q0, cast_q q1, cast_q q2]
      field_simp
      ring
    rw [e, ← hsum, mul_zero]
  have hA2 : A2 ≠ 0 := by
    simp only [A2]
    exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.2 hq2) (by exact_mod_cast q0.den_nz))
      (by exact_mod_cast q1.den_nz)
  have hsq : ∀ N : ℕ, (N : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt N := fun N => by
    rw [Real.sqrt_eq_rpow]; norm_num
  rcases lt_or_gt_of_ne hA2 with hneg | hpos
  · obtain ⟨κ, hκ, N₀, H⟩ := quadratic_ones_sqrt h0.le h1 hirr (neg_pos.2 hneg)
      (a := -A2) (b := -A1) (c := -A0) (by push_cast; linarith)
    exact ⟨κ, hκ, N₀, fun N hN => by rw [hsq]; exact H N hN⟩
  · obtain ⟨κ, hκ, N₀, H⟩ := quadratic_ones_sqrt h0.le h1 hirr hpos hrel
    exact ⟨κ, hκ, N₀, fun N hN => by rw [hsq]; exact H N hN⟩

end NormalNumbers.SqrtTwoRoutes.QuadraticOnes
