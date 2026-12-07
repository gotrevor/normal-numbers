/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadraticOnes

/-!
# Integer carries of every degree, and the gap witness for algebraic `y` 🧮

The degree-three route, set up for every degree `D` at once.  Fix
`y ∈ [0, 1)` with digits `dg y k`, `θ m = fract (2^m y)` (`orb y m`).

* `Qp y j R`, the tail of `2^R y^j`, by recursion on `j`:
  `Qp 0 R = 0`, `Qp (j+1) R = Σ_{k<R} dg k · Qp j (R-1-k) + θ R · y^j`;
  `Pp 0 R = 2^R`, `Pp (j+1) R = Σ_{k<R} dg k · Pp j (R-1-k)` (integers).
  **`split`**: `2^R y^j = Pp j R + Qp j R`.  In one-based support language `Qp j R` is
  `Σ_{n > R} r_j(n) 2^(R-n)`, `r_j(n)` the number of `j`-tuples of support elements summing to `n`.
* `Qp_nonneg`, `Qp_step` (a one at `k < R` gives `Qp j (R-1-k) ≤ Qp (j+1) R`),
  `Qp_ratio_iter` (`y^n · Qp j R ≤ Qp (j+n) R`: the "`0` in the support" device, with a loss `y^n`).
* `IsSum y j s`: `s` is a sum of `j` one-based support positions (`k + 1` for a one at `k`).
  **`Qp_lower`**: `IsSum y j s`, `s ≤ R` give `θ (R - s) ≤ Qp (j+1) R`.
* `Free y j R g`: no sum of `1..j` support positions lies in `(R, R + g]`.
  **`Qp_upper`**: `Free y j R g` gives `2^g · Qp j R ≤ (R + 1)^j`.
* For `Σ_{j ≤ D} cf j · y^j = 0`, the integer carry `Tp R = -Σ_j cf j · Pp j R` equals
  `Σ_j cf j · Qp j R` (`Tp_eq`).
* **`poly_gap`** (dyadic Liouville, degree `D ≥ 1`, no rational root): a one in `[h, D h + M)`,
  `M = Σ_j j |cf j|`.  `poly_gap_needs_no_rational_root`: the guard (false for `y = 1/2`).
* **`witness`** (the key gap lemma): leading coefficient `a > 0`; `IsSum y j' s` with `j' < D`,
  `s ≤ R`; a one at `i ≥ R - s`; `Free y (D-1) R g`; and
  `(Σ_{j<D} |cf j|) (R+1)^D 2^(i - (R-s) + 1) < a y^(D-1) 2^g`.  Then `1 ≤ Tp R`.

Weight.  This is infrastructure toward an elementary proof of the classical BBCP digit-sum
bound in every degree; nothing here is new mathematics, and the counting step is not yet done.
-/

namespace NormalNumbers.SqrtTwoRoutes.PolyCarry

open NormalNumbers TriplePin TwoFrequency WindowedBlock EightBridge OnesTransfer QuadraticOnes
open scoped Classical

/-! ## The tails -/

/-- The tail of `2^R y^j`. -/
noncomputable def Qp (y : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j + 1, R => ∑ k ∈ Finset.range R, (dg y k : ℝ) * Qp y j (R - 1 - k) + orb y R * y ^ j

/-- The integer part of `2^R y^j`. -/
noncomputable def Pp (y : ℝ) : ℕ → ℕ → ℤ
  | 0, R => 2 ^ R
  | j + 1, R => ∑ k ∈ Finset.range R, (dg y k : ℤ) * Pp y j (R - 1 - k)

lemma Qp_zero (y : ℝ) (R : ℕ) : Qp y 0 R = 0 := rfl

lemma Qp_succ (y : ℝ) (j R : ℕ) :
    Qp y (j + 1) R = ∑ k ∈ Finset.range R, (dg y k : ℝ) * Qp y j (R - 1 - k) + orb y R * y ^ j :=
  rfl

lemma Pp_zero (y : ℝ) (R : ℕ) : Pp y 0 R = 2 ^ R := rfl

lemma Pp_succ (y : ℝ) (j R : ℕ) :
    Pp y (j + 1) R = ∑ k ∈ Finset.range R, (dg y k : ℤ) * Pp y j (R - 1 - k) := rfl

lemma split {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (j : ℕ) :
    ∀ R, (2 : ℝ) ^ R * y ^ j = Pp y j R + Qp y j R := by
  induction j with
  | zero => intro R; rw [Pp_zero, Qp_zero]; push_cast; ring
  | succ j ih =>
    intro R
    have h1 : (2 : ℝ) ^ R * y =
        (∑ k ∈ Finset.range R, (2 : ℝ) ^ (R - 1 - k) * dg y k) + orb y R := by
      rw [← floor_code hy0 hy1]; exact pow_mul_eq y R
    have e : (2 : ℝ) ^ R * y ^ (j + 1) = ((2 : ℝ) ^ R * y) * y ^ j := by ring
    rw [e, h1, add_mul, Finset.sum_mul, Pp_succ, Qp_succ]
    push_cast
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    have := ih (R - 1 - k)
    linear_combination (dg y k : ℝ) * this

lemma Qp_nonneg (y : ℝ) (hy0 : 0 ≤ y) (j : ℕ) : ∀ R, 0 ≤ Qp y j R := by
  induction j with
  | zero => intro R; rw [Qp_zero]
  | succ j ih =>
    intro R; rw [Qp_succ]
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (ih _))
      (mul_nonneg (orb_nonneg y R) (pow_nonneg hy0 j))

lemma Qp_step (y : ℝ) (hy0 : 0 ≤ y) {j R k : ℕ} (hk : k < R) (hd : dg y k = 1) :
    Qp y j (R - 1 - k) ≤ Qp y (j + 1) R := by
  rw [Qp_succ]
  have h1 := Finset.single_le_sum (f := fun k => (dg y k : ℝ) * Qp y j (R - 1 - k))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (Qp_nonneg y hy0 j _)) (Finset.mem_range.2 hk)
  simp only [hd, Nat.cast_one, one_mul] at h1
  have := mul_nonneg (orb_nonneg y R) (pow_nonneg hy0 j)
  linarith

lemma Qp_ratio (y : ℝ) (hy0 : 0 ≤ y) (j : ℕ) : ∀ R, y * Qp y j R ≤ Qp y (j + 1) R := by
  induction j with
  | zero => intro R; rw [Qp_zero, mul_zero]; exact Qp_nonneg y hy0 1 R
  | succ j ih =>
    intro R
    rw [Qp_succ y (j + 1) R, Qp_succ y j R, mul_add, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range R, y * ((dg y k : ℝ) * Qp y j (R - 1 - k)) ≤
        (dg y k : ℝ) * Qp y (j + 1) (R - 1 - k) := fun k _ => by
      have h := ih (R - 1 - k)
      have hd : (0 : ℝ) ≤ dg y k := Nat.cast_nonneg _
      calc y * ((dg y k : ℝ) * Qp y j (R - 1 - k)) = (dg y k : ℝ) * (y * Qp y j (R - 1 - k)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hd
    have := Finset.sum_le_sum hterm
    have e : y * (orb y R * y ^ j) = orb y R * y ^ (j + 1) := by ring
    linarith

lemma Qp_ratio_iter (y : ℝ) (hy0 : 0 ≤ y) (n : ℕ) : ∀ j R, y ^ n * Qp y j R ≤ Qp y (j + n) R := by
  induction n with
  | zero => intro j R; simp
  | succ n ih =>
    intro j R
    have h1 := ih j R
    have h2 := Qp_ratio y hy0 (j + n) R
    have hy : 0 ≤ y := hy0
    calc y ^ (n + 1) * Qp y j R = y * (y ^ n * Qp y j R) := by ring
      _ ≤ y * Qp y (j + n) R := mul_le_mul_of_nonneg_left h1 hy
      _ ≤ Qp y (j + n + 1) R := h2

/-! ## Sums of support positions -/

/-- `s` is a sum of `j` one-based support positions of `y`. -/
def IsSum (y : ℝ) : ℕ → ℕ → Prop
  | 0, s => s = 0
  | j + 1, s => ∃ k, dg y k = 1 ∧ k + 1 ≤ s ∧ IsSum y j (s - (k + 1))

lemma isSum_zero (y : ℝ) (s : ℕ) : IsSum y 0 s ↔ s = 0 := Iff.rfl

lemma isSum_succ (y : ℝ) (j s : ℕ) :
    IsSum y (j + 1) s ↔ ∃ k, dg y k = 1 ∧ k + 1 ≤ s ∧ IsSum y j (s - (k + 1)) := Iff.rfl

lemma isSum_add {y : ℝ} {j s k : ℕ} (hs : IsSum y j s) (hd : dg y k = 1) :
    IsSum y (j + 1) (s + (k + 1)) :=
  (isSum_succ y j _).2 ⟨k, hd, by omega, by rwa [show s + (k + 1) - (k + 1) = s by omega]⟩

lemma Qp_lower (y : ℝ) (hy0 : 0 ≤ y) (j : ℕ) :
    ∀ s R, IsSum y j s → s ≤ R → orb y (R - s) ≤ Qp y (j + 1) R := by
  induction j with
  | zero =>
    intro s R hs _
    rw [isSum_zero] at hs; subst hs
    rw [Qp_succ]; simp [Qp_zero]
  | succ j ih =>
    intro s R hs hsR
    obtain ⟨k, hd, hks, hs'⟩ := (isSum_succ y j s).1 hs
    have h1 := ih (s - (k + 1)) (R - 1 - k) hs' (by omega)
    rw [show R - 1 - k - (s - (k + 1)) = R - s by omega] at h1
    exact h1.trans (Qp_step y hy0 (by omega) hd)

/-- No sum of `1..j` support positions lies in `(R, R + g]`. -/
def Free (y : ℝ) (j R g : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ j → ∀ s, IsSum y i s → ¬ (R < s ∧ s ≤ R + g)

lemma Free.mono {y : ℝ} {j j' R g : ℕ} (h : Free y j R g) (hj : j' ≤ j) : Free y j' R g :=
  fun i h1 h2 => h i h1 (h2.trans hj)

lemma onesCount_le_self (y : ℝ) (R : ℕ) : onesCount y R ≤ R :=
  (Finset.card_filter_le _ _).trans (Finset.card_range R).le

lemma Qp_upper (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (g : ℕ) (j : ℕ) :
    ∀ R, Free y j R g → (2 : ℝ) ^ g * Qp y j R ≤ ((R : ℝ) + 1) ^ j := by
  induction j with
  | zero => intro R _; rw [Qp_zero, mul_zero]; positivity
  | succ j ih =>
    intro R hF
    have hz : ∀ i < g, dg y (R + i) = 0 := by
      intro i hi
      by_contra hne
      have h1 : dg y (R + i) = 1 := by have := dg_le y (R + i); omega
      have hs : IsSum y 1 (R + i + 1) :=
        (isSum_succ y 0 _).2 ⟨R + i, h1, le_rfl, (isSum_zero y _).2 (by omega)⟩
      exact hF 1 le_rfl (by omega) _ hs ⟨by omega, by omega⟩
    have hθ := orb_small y R g hz
    have hsub : ∀ k < R, dg y k = 1 → Free y j (R - 1 - k) g := by
      intro k hk hd i hi1 hij s hs hR
      exact hF (i + 1) (by omega) (by omega) (s + (k + 1)) (isSum_add hs hd) ⟨by omega, by omega⟩
    rw [Qp_succ, mul_add, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range R, (2 : ℝ) ^ g * ((dg y k : ℝ) * Qp y j (R - 1 - k)) ≤
        (R : ℝ) ^ j * dg y k := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (dg_le y k) with h | h
      · simp [h]
      · rw [h, Nat.cast_one, one_mul, mul_one]
        refine (ih _ (hsub k hk' h)).trans ?_
        have : ((R - 1 - k : ℕ) : ℝ) + 1 ≤ R := by
          have : R - 1 - k + 1 ≤ R := by omega
          exact_mod_cast this
        exact pow_le_pow_left₀ (by positivity) this j
    have hsum := Finset.sum_le_sum hterm
    have hsum2 : ∑ k ∈ Finset.range R, (R : ℝ) ^ j * dg y k = (R : ℝ) ^ j * onesCount y R := by
      rw [onesCount_sum, Finset.mul_sum]
    rw [hsum2] at hsum
    have hS : (onesCount y R : ℝ) ≤ R := by exact_mod_cast onesCount_le_self y R
    have hRj : (0 : ℝ) ≤ (R : ℝ) ^ j := by positivity
    have hS' := mul_le_mul_of_nonneg_left hS hRj
    have hlast : (2 : ℝ) ^ g * (orb y R * y ^ j) ≤ 1 := by
      have h1 : y ^ j ≤ 1 := pow_le_one₀ hy0 hy1.le
      have h2 : 0 ≤ (2 : ℝ) ^ g * orb y R := mul_nonneg (by positivity) (orb_nonneg y R)
      have := mul_le_mul_of_nonneg_left h1 h2
      nlinarith
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hp1 : (R : ℝ) ^ j ≤ ((R : ℝ) + 1) ^ j := pow_le_pow_left₀ hR0 (by linarith) j
    have hp2 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ j := one_le_pow₀ (by linarith)
    have hfin : (R : ℝ) ^ j * R + 1 ≤ ((R : ℝ) + 1) ^ (j + 1) := by
      rw [pow_succ]; nlinarith
    linarith

/-! ## The integer carry -/

/-- The integer carry `Tp R = -Σ_{j ≤ D} cf j · Pp j R`. -/
noncomputable def Tp (y : ℝ) (D : ℕ) (cf : ℕ → ℤ) (R : ℕ) : ℤ :=
  -∑ j ∈ Finset.range (D + 1), cf j * Pp y j R

lemma Tp_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} {cf : ℕ → ℤ}
    (hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0) (R : ℕ) :
    (Tp y D cf R : ℝ) = ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * Qp y j R := by
  unfold Tp; push_cast
  have e : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * ((2 : ℝ) ^ R * y ^ j) = 0 := by
    rw [show ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * ((2 : ℝ) ^ R * y ^ j) =
        2 ^ R * ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring, hpoly, mul_zero]
  simp_rw [split hy0 hy1, mul_add, Finset.sum_add_distrib] at e
  linarith

/-! ## Dyadic Liouville in degree `D` -/

/-- `M = Σ_{j ≤ D} j |cf j|`. -/
def cM (D : ℕ) (cf : ℕ → ℤ) : ℕ := ∑ j ∈ Finset.range (D + 1), j * (cf j).natAbs

lemma pow_sub_pow_abs_le {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (j : ℕ) : |r ^ j - y ^ j| ≤ j * |r - y| := by
  have h := abs_pow_sub_pow_le (a := r) (b := y) (n := j)
  have hm : max |r| |y| ≤ 1 := max_le (by rw [abs_of_nonneg hr0]; exact hr1)
    (by rw [abs_of_nonneg hy0]; exact hy1)
  have hm' : max |r| |y| ^ (j - 1) ≤ 1 := pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hm
  have h0 : 0 ≤ |r - y| * j := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  calc |r ^ j - y ^ j| ≤ |r - y| * j * max |r| |y| ^ (j - 1) := h
    _ ≤ |r - y| * j * 1 := mul_le_mul_of_nonneg_left hm' h0
    _ = j * |r - y| := by ring

/-- **Dyadic Liouville, degree `D`**: if `Σ_{j ≤ D} cf j · y^j = 0` and the polynomial has no
rational root, every window `[h, D h + M)` holds a one. -/
theorem poly_gap {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 1 ≤ D) {cf : ℕ → ℤ}
    (hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0)
    (hnr : ∀ r : ℚ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r : ℝ) ^ j ≠ 0) (h : ℕ) :
    ∃ i, h ≤ i ∧ i < D * h + cM D cf ∧ dg y i = 1 := by
  by_contra hno
  push Not at hno
  set M := cM D cf
  set m := (D - 1) * h + M
  have hz : ∀ j < m, dg y (h + j) = 0 := by
    intro j hj
    have hlt : h + j < D * h + M := by
      have : D * h = (D - 1) * h + h := by
        rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
      omega
    have := hno (h + j) (by omega) hlt
    have := dg_le y (h + j)
    omega
  have hsmall := orb_small y h m hz
  set Y := ⌊(2 : ℝ) ^ h * y⌋
  set θ := orb y h
  have hY : (2 : ℝ) ^ h * y = Y + θ := pow_mul_eq y h
  have hθ0 : 0 ≤ θ := orb_nonneg y h
  have hp : (0 : ℝ) < 2 ^ h := by positivity
  have hY0 : (0 : ℝ) ≤ Y := by
    have : (0 : ℤ) ≤ Y := Int.floor_nonneg.2 (by positivity)
    exact_mod_cast this
  have hYle : (Y : ℝ) ≤ 2 ^ h := by
    have := Int.floor_le ((2 : ℝ) ^ h * y)
    have : (2 : ℝ) ^ h * y ≤ 2 ^ h := by nlinarith
    linarith
  set r : ℝ := (Y : ℝ) / 2 ^ h
  have hr0 : 0 ≤ r := div_nonneg hY0 hp.le
  have hr1 : r ≤ 1 := (div_le_one hp).2 hYle
  have hyr : y - r = θ / 2 ^ h := by
    simp only [r]; field_simp; linarith
  -- the nonzero integer
  set E : ℤ := ∑ j ∈ Finset.range (D + 1), cf j * Y ^ j * 2 ^ ((D - j) * h)
  have hE : (E : ℝ) = 2 ^ (D * h) * ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * r ^ j := by
    simp only [E]; push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hj' : j ≤ D := by have := Finset.mem_range.1 hj; omega
    have hpow : (2 : ℝ) ^ (D * h) = 2 ^ ((D - j) * h) * (2 ^ h) ^ j := by
      rw [← pow_mul, ← pow_add, mul_comm h j, ← add_mul, Nat.sub_add_cancel hj']
    simp only [r]; rw [hpow, div_pow]
    have : ((2 : ℝ) ^ h) ^ j ≠ 0 := by positivity
    field_simp
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * r ^ j = 0 := by
      have : (E : ℝ) = 0 := by rw [h0]; simp
      rw [hE] at this
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    apply hnr ((Y : ℚ) / 2 ^ h)
    push_cast
    exact h1
  have hE1 : (1 : ℝ) ≤ |(E : ℝ)| := by
    have : (1 : ℤ) ≤ |E| := Int.one_le_abs hE0
    exact_mod_cast this
  -- `|p(r)| ≤ M (y - r)`
  have hdiff : |∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * r ^ j| ≤ M * (θ / 2 ^ h) := by
    have e : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * r ^ j =
        ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r ^ j - y ^ j) := by
      rw [show ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r ^ j - y ^ j) =
          ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * r ^ j -
            ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring, hpoly,
        sub_zero]
    rw [e]
    have hry : |r - y| = θ / 2 ^ h := by
      rw [abs_sub_comm, hyr, abs_of_nonneg (div_nonneg hθ0 hp.le)]
    calc |∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r ^ j - y ^ j)|
        ≤ ∑ j ∈ Finset.range (D + 1), |(cf j : ℝ) * (r ^ j - y ^ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), ((j * (cf j).natAbs : ℕ) : ℝ) * (θ / 2 ^ h) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have h1 := pow_sub_pow_abs_le hr0 hr1 hy0 hy1.le j
          rw [hry] at h1
          have h2 : |(cf j : ℝ)| = ((cf j).natAbs : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [h2]; push_cast
          have h3 : (0 : ℝ) ≤ ((cf j).natAbs : ℝ) := Nat.cast_nonneg _
          calc ((cf j).natAbs : ℝ) * |r ^ j - y ^ j| ≤ ((cf j).natAbs : ℝ) * (j * (θ / 2 ^ h)) :=
                mul_le_mul_of_nonneg_left h1 h3
            _ = _ := by ring
      _ = M * (θ / 2 ^ h) := by
          rw [← Finset.sum_mul]; simp only [M, cM]; push_cast; rfl
  -- `1 ≤ M θ 2^((D-1) h)`
  have hkey : (1 : ℝ) ≤ M * (θ * 2 ^ ((D - 1) * h)) := by
    rw [hE, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (D * h))] at hE1
    have hDh : (2 : ℝ) ^ (D * h) = 2 ^ ((D - 1) * h) * 2 ^ h := by
      rw [← pow_add]; congr 1
      rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
    have := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 ^ (D * h))
    rw [hDh] at this hE1
    have e : (2 : ℝ) ^ ((D - 1) * h) * 2 ^ h * (M * (θ / 2 ^ h)) =
        M * (θ * 2 ^ ((D - 1) * h)) := by field_simp
    linarith
  have hm : (2 : ℝ) ^ m = 2 ^ ((D - 1) * h) * 2 ^ M := by rw [pow_add]
  rw [hm] at hsmall
  have hM : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  -- `2^M ≤ M · (θ 2^((D-1)h) 2^M) ≤ M < 2^M`
  have hX : θ * 2 ^ ((D - 1) * h) * 2 ^ M ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 ^ M)
  have h2 := mul_le_mul_of_nonneg_left hX hM0
  nlinarith

/-- **Guard check**: without the no-rational-root hypothesis `poly_gap` is false
(`y = 1/2`, `2y - 1 = 0`, `D = 1`, `h = 1`: no one in `[1, 3)`). -/
theorem poly_gap_needs_no_rational_root : ¬ ∀ (y : ℝ), 0 ≤ y → y < 1 → ∀ (D : ℕ), 1 ≤ D →
    ∀ cf : ℕ → ℤ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0 →
      ∀ h : ℕ, ∃ i, h ≤ i ∧ i < D * h + cM D cf ∧ dg y i = 1 := by
  intro H
  set cf : ℕ → ℤ := fun j => if j = 0 then -1 else 2
  have hpoly : ∑ j ∈ Finset.range (1 + 1), (cf j : ℝ) * (1 / 2 : ℝ) ^ j = 0 := by
    simp [cf, Finset.sum_range_succ]
  obtain ⟨i, hi1, hi2, hd⟩ := H (1 / 2) (by norm_num) (by norm_num) 1 le_rfl cf hpoly 1
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [ChangeTransfer.dg_half] at hd
  exact absurd hd (by norm_num)

/-! ## The gap witness -/

/-- **The gap witness, degree `D`.**  Leading coefficient `cf D = a > 0`.  If `s ≤ R` is a sum of
`j' < D` support positions, `i ≥ R - s` is a one, no sum of `1..D-1` support positions lies in
`(R, R + g]`, and `(Σ_{j<D} |cf j|) (R+1)^D 2^(i - (R-s) + 1) < a y^(D-1) 2^g`, then the
integer carry is positive: `1 ≤ Tp R`. -/
theorem witness {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 1 ≤ D) {cf : ℕ → ℤ}
    (hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0) (ha : 0 < cf D)
    {R s i g j' : ℕ} (hj' : j' + 1 ≤ D) (hs : IsSum y j' s) (hsR : s ≤ R) (hi : R - s ≤ i)
    (hdi : dg y i = 1) (hF : Free y (D - 1) R g)
    (hbig : (∑ j ∈ Finset.range D, |(cf j : ℝ)|) * ((R : ℝ) + 1) ^ D * 2 ^ (i - (R - s) + 1) <
      (cf D : ℝ) * y ^ (D - 1) * 2 ^ g) :
    1 ≤ Tp y D cf R := by
  have hT := Tp_eq hy0 hy1 hpoly R
  rw [Finset.sum_range_succ] at hT
  set low := ∑ j ∈ Finset.range D, (cf j : ℝ) * Qp y j R
  set Mt := (∑ j ∈ Finset.range D, |(cf j : ℝ)|) * ((R : ℝ) + 1) ^ D
  set G : ℝ := 2 ^ g
  set E : ℝ := 2 ^ (i - (R - s) + 1)
  have hG : 0 < G := by positivity
  have hE : 0 < E := by positivity
  have hR1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) R; linarith
  -- the lower-degree tail
  have hL : -Mt ≤ G * low := by
    simp only [Mt, low]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro j hj
    have hjD : j ≤ D - 1 := by have := Finset.mem_range.1 hj; omega
    have hq := Qp_upper y hy0 hy1 g j R (hF.mono hjD)
    have hq0 := Qp_nonneg y hy0 j R
    have hpow : ((R : ℝ) + 1) ^ j ≤ ((R : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ hR1 (by have := Finset.mem_range.1 hj; omega)
    have hGq : 0 ≤ G * Qp y j R := mul_nonneg hG.le hq0
    have hc := neg_abs_le (cf j : ℝ)
    have hca := abs_nonneg (cf j : ℝ)
    have h1 : -|(cf j : ℝ)| * (G * Qp y j R) ≤ (cf j : ℝ) * (G * Qp y j R) :=
      mul_le_mul_of_nonneg_right hc hGq
    have h2 : |(cf j : ℝ)| * (G * Qp y j R) ≤ |(cf j : ℝ)| * ((R : ℝ) + 1) ^ D :=
      mul_le_mul_of_nonneg_left (hq.trans hpow) hca
    have e : G * ((cf j : ℝ) * Qp y j R) = (cf j : ℝ) * (G * Qp y j R) := by ring
    rw [e]; linarith
  -- the top term
  have hθ : 1 ≤ E * orb y (R - s) := by
    have := orb_large y hi hdi
    simpa [E] using this
  have hQD : y ^ (D - 1) ≤ E * Qp y D R := by
    have h1 := Qp_lower y hy0 j' s R hs hsR
    have h2 := Qp_ratio_iter y hy0 (D - 1 - j') (j' + 1) R
    rw [show j' + 1 + (D - 1 - j') = D by omega] at h2
    have h3 : y ^ (D - 1) ≤ y ^ (D - 1 - j') := pow_le_pow_of_le_one hy0 hy1.le (by omega)
    have hyp : 0 ≤ y ^ (D - 1) := pow_nonneg hy0 _
    calc y ^ (D - 1) ≤ y ^ (D - 1) * (E * orb y (R - s)) := le_mul_of_one_le_right hyp hθ
      _ ≤ y ^ (D - 1 - j') * (E * orb y (R - s)) :=
          mul_le_mul_of_nonneg_right h3 (by have := orb_nonneg y (R - s); positivity)
      _ = E * (y ^ (D - 1 - j') * orb y (R - s)) := by ring
      _ ≤ E * (y ^ (D - 1 - j') * Qp y (j' + 1) R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hy0 _)) hE.le
      _ ≤ E * Qp y D R := mul_le_mul_of_nonneg_left h2 hE.le
  have haR : (0 : ℝ) < cf D := by exact_mod_cast ha
  have h1 : E * (-Mt) ≤ E * (G * low) := mul_le_mul_of_nonneg_left hL hE.le
  have h2 : (cf D : ℝ) * G * y ^ (D - 1) ≤ (cf D : ℝ) * G * (E * Qp y D R) :=
    mul_le_mul_of_nonneg_left hQD (by positivity)
  have hpos : (0 : ℝ) < Tp y D cf R := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hE hG).le hc
    rw [hT] at this
    have e : E * G * (low + (cf D : ℝ) * Qp y D R) =
        E * (G * low) + (cf D : ℝ) * G * (E * Qp y D R) := by ring
    rw [e] at this
    have hb : Mt * E < (cf D : ℝ) * y ^ (D - 1) * G := hbig
    nlinarith
  have : (0 : ℤ) < Tp y D cf R := by exact_mod_cast hpos
  omega

end NormalNumbers.SqrtTwoRoutes.PolyCarry
