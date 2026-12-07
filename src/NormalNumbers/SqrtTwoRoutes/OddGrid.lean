/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Obstruction O1 is sharp: one run bit per family bit, in every dimension

Obstruction O1 to the disjunctive-algebraic route says that a family of `d` reals with integer
coefficients bounded by `M` buys about `d log₂(M + 1)` bits of closeness to an integer, at any
single dyadic clock, and no more.  Two halves:

* `dirichlet_break_even` (upper half, pigeonhole): for any reals `y`, some nonzero coefficient
  vector with `|a i| ≤ M` puts `2^n ∑ a i y i` within `M^(-d)` of an integer.
* `odd_grid_run_floor` (lower half, sharpness): on the odd-denominator grid
  `y i = (M+1)^i / (M+1)^d`, every allowed nonzero combination stays at least `(M+1)^(-d)` from
  every integer, simultaneously at every dyadic clock.

Stated 2026-11-28.
-/

namespace NormalNumbers.SqrtTwoRoutes.OddGrid

/-- Signed digits strictly below `B` in absolute value, not all zero, give a numerator
`∑ a i * B^i` that `B^d` does not divide. -/
theorem not_pow_dvd_signed_digits (B : ℤ) (hB : 0 < B) :
    ∀ (d : ℕ) (a : Fin d → ℤ), a ≠ 0 → (∀ i, |a i| < B) →
      ¬ B ^ d ∣ ∑ i, a i * B ^ (i.val) := by
  intro d
  induction d with
  | zero => intro a ha _ _; exact ha (Subsingleton.elim a 0)
  | succ d ih =>
    intro a ha hb hdvd
    rw [Fin.sum_univ_succ] at hdvd
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hdvd
    have hsum : B ∣ ∑ i : Fin d, a i.succ * (B ^ (i.val) * B) :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_mul_left B _) _
    have h0 : B ∣ a 0 :=
      (dvd_add_left hsum).mp (dvd_trans (dvd_mul_left B (B ^ d)) hdvd)
    have ha0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd h0 (hb 0)
    have ha' : (fun i : Fin d => a i.succ) ≠ 0 := by
      intro h
      apply ha
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha0
      · simpa using congrFun h j
    apply ih (fun i => a i.succ) ha' (fun i => hb _)
    rw [ha0, zero_add] at hdvd
    have hB0 : B ≠ 0 := hB.ne'
    have : ∑ i : Fin d, a i.succ * (B ^ (i.val) * B)
        = (∑ i : Fin d, a i.succ * B ^ (i.val)) * B := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this] at hdvd
    exact (mul_dvd_mul_iff_right hB0).mp hdvd

/-- **Dirichlet break-even (upper half of O1).** -/
theorem dirichlet_break_even (d : ℕ) (hd : 0 < d) (y : Fin d → ℝ) (M : ℕ) (hM : 0 < M)
    (n : ℕ) :
    ∃ a : Fin d → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ M) ∧
      |(2 : ℝ) ^ n * ∑ i, (a i : ℝ) * y i - round ((2 : ℝ) ^ n * ∑ i, (a i : ℝ) * y i)|
        ≤ 1 / (M : ℝ) ^ d := by
  set K : ℕ := M ^ d with hK
  have hKpos : 0 < K := pow_pos hM d
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  let u : (Fin d → Fin (M + 1)) → ℝ := fun c =>
    (2 : ℝ) ^ n * ∑ i, ((c i : ℕ) : ℝ) * y i
  let f : (Fin d → Fin (M + 1)) → ℕ := fun c => ⌊Int.fract (u c) * K⌋₊
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Fin d → Fin (M + 1))),
      f c ∈ Finset.range K := by
    intro c _
    rw [Finset.mem_range]
    apply Nat.floor_lt' hKpos.ne' |>.mpr
    have := Int.fract_lt_one (u c)
    nlinarith
  have hcard : (Finset.range K).card < (Finset.univ : Finset (Fin d → Fin (M + 1))).card := by
    simp only [Finset.card_range, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hK]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self M) hd.ne'
  obtain ⟨c, -, c', -, hcc, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => ((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hcc
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this)
  · intro i
    have h1 := (c i).isLt
    have h2 := (c' i).isLt
    show |((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)| ≤ (M : ℤ)
    rw [abs_le]
    constructor <;> omega
  · have hsum :
        (2 : ℝ) ^ n * ∑ i, (((((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ) : ℤ)) : ℝ) * y i
        = u c - u c' := by
      simp only [u]; push_cast
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    refine (round_le _ (⌊u c⌋ - ⌊u c'⌋)).trans ?_
    have hfl : |Int.fract (u c) * K - Int.fract (u c') * K| < 1 := by
      have a1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (u c)) hKR.le)
      have a2 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (u c')) hKR.le)
      have b1 := Nat.lt_floor_add_one (Int.fract (u c) * K)
      have b2 := Nat.lt_floor_add_one (Int.fract (u c') * K)
      have : (f c : ℝ) = f c' := by rw [hf]
      simp only [f] at this
      rw [abs_lt]; constructor <;> linarith
    have : u c - u c' - ((⌊u c⌋ - ⌊u c'⌋ : ℤ) : ℝ)
        = Int.fract (u c) - Int.fract (u c') := by
      simp only [Int.fract]; push_cast; ring
    rw [this]
    rw [← sub_mul, abs_mul, abs_of_pos hKR] at hfl
    have hMd : (M : ℝ) ^ d = K := by rw [hK]; push_cast; rfl
    rw [hMd, le_div_iff₀ hKR]
    exact hfl.le

/-- **Odd-grid run floor (sharpness of O1).**  Simultaneously at all dyadic clocks. -/
theorem odd_grid_run_floor (d M : ℕ) (hd : 0 < d) (hM : 0 < M) (hodd : Odd (M + 1))
    (n : ℕ) (a : Fin d → ℤ) (ha : a ≠ 0) (hb : ∀ i, |a i| ≤ M) (z : ℤ) :
    1 / ((M + 1 : ℕ) : ℝ) ^ d ≤
      |(2 : ℝ) ^ n * (∑ i : Fin d,
        (a i : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (i.val) / ((M + 1 : ℕ) : ℝ) ^ d) - z| := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = M + 1 := ⟨_, rfl⟩
  rw [← hBdef]
  have hBpos : (0 : ℤ) < B := by rw [hBdef]; positivity
  have hbB : ∀ i, |a i| < (B : ℤ) := fun i => by
    have := hb i; rw [hBdef]; push_cast; linarith
  set N : ℤ := ∑ i, a i * (B : ℤ) ^ (i.val) with hN
  have hNd : ¬ (B : ℤ) ^ d ∣ N := not_pow_dvd_signed_digits B hBpos d a ha hbB
  obtain ⟨k, hk⟩ := hodd
  have hcop : IsCoprime ((B : ℤ) ^ d) ((2 : ℤ) ^ n) := by
    apply IsCoprime.pow
    refine ⟨1, -(k : ℤ), ?_⟩
    rw [hBdef]; push_cast
    have : ((M : ℤ) + 1) = 2 * k + 1 := by exact_mod_cast hk
    rw [this]; ring
  have hne : (2 : ℤ) ^ n * N - z * (B : ℤ) ^ d ≠ 0 := by
    intro h
    apply hNd
    have : (B : ℤ) ^ d ∣ (2 : ℤ) ^ n * N := ⟨z, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hBR : (0 : ℝ) < (B : ℝ) ^ d := by
    have : (0 : ℝ) < B := by exact_mod_cast hBpos
    positivity
  have key : (2 : ℝ) ^ n * (∑ i : Fin d, (a i : ℝ) * (B : ℝ) ^ (i.val) / (B : ℝ) ^ d) - z
      = (((2 : ℤ) ^ n * N - z * (B : ℤ) ^ d : ℤ) : ℝ) / (B : ℝ) ^ d := by
    rw [← Finset.sum_div, hN]
    field_simp
    push_cast
    ring
  rw [key, abs_div, abs_of_pos hBR]
  apply div_le_div_of_nonneg_right _ hBR.le
  exact_mod_cast Int.one_le_abs hne

end NormalNumbers.SqrtTwoRoutes.OddGrid
