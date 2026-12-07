/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GapSieve

/-!
# Quartic bin deficits imply covering

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`bucket r Q b`: the subsets `S ⊆ range r` whose phase `F_S/√2` (integer lifts) lies in bin
`[b/Q, (b+1)/Q)`.
* `all_bins`: `Σ_b (μ - n_b)^4 < μ^4` (natural subtraction, one-sided deficits) ⇒ every
  bin occupied.
* `cover_of_deficit`: at `Q = 2^(m+6)` this gives `GapSieve.CoverAt r m`.
* `three_fifths`: `Σ_b (2^(2t) - n_b)^4 ≤ C·2^(7t)` with `C < 2^t` at `r = 5t`, `Q = 2^(3t)` gives
  `CoverAt (5t) (3t - 6)`, i.e. a rate `r ≈ (5/3) m`.

**POSITIVE (kernel), conditional** on the quartic deficit bound (named input, unproved for large
`t`; expected size `2^(2t)`).  Numerics: `experiments/allphase/fourth_moment_bins.py`.
-/

namespace NormalNumbers.SqrtTwoRoutes.BinFourthMoment
open Finset

/-- Count subset phases in a half-open bin on the circle, allowing integer lifts. -/
noncomputable def bucket (r Q : ℕ) (b : ℤ) : Finset (Finset ℕ) := by
  classical
  exact ((range r).powerset).filter fun S => ∃ n : ℤ,
    (b:ℝ) ≤ Q*((PrimeAvgDecay.Fv S:ℝ)/Real.sqrt 2+n) ∧
      Q*((PrimeAvgDecay.Fv S:ℝ)/Real.sqrt 2+n) < b+1

/-- Missing one bin already contributes the entire fourth power of the reference count. -/
theorem all_bins {r Q μ : ℕ}
    (h : ∑ b ∈ range Q, (μ - (bucket r Q b).card)^4 < μ^4) :
    ∀ b < Q, (bucket r Q b).Nonempty := by
  intro b hb
  by_contra hempty
  have he := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hh := Finset.single_le_sum (f := fun j : ℕ => (μ-(bucket r Q (j:ℤ)).card)^4)
    (fun j _ => Nat.zero_le _) (mem_range.mpr hb)
  rw [he] at hh
  simp only [Finset.card_empty, Nat.sub_zero] at hh
  omega

/-- Occupied bins of width 1/Q meet every interval of width 2/Q. -/
theorem cover_of_deficit {r m μ : ℕ} (Q : ℕ) (hQ : Q = 2^(m+6))
    (h : ∑ b ∈ range Q, (μ - (bucket r Q b).card)^4 < μ^4) :
    GapSieve.CoverAt r m := by
  classical
  have hQpos : 0 < Q := hQ ▸ Nat.two_pow_pos _
  have hQi : (0:ℤ) < Q := by exact_mod_cast hQpos
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQpos
  intro x
  let a : ℤ := ⌈(Q:ℝ)*x⌉
  let b := a % (Q:ℤ)
  let t := a / (Q:ℤ)
  have hb0 : 0 ≤ b := Int.emod_nonneg _ hQi.ne'
  have hbQ : b < Q := Int.emod_lt_of_pos _ hQi
  have ha : b + (Q:ℤ)*t = a := Int.emod_add_mul_ediv _ _
  have hb : b.toNat < Q := by exact_mod_cast (show (b.toNat:ℤ) < Q by rwa [Int.toNat_of_nonneg hb0])
  obtain ⟨S,hS⟩ := all_bins h b.toNat hb
  rw [Int.toNat_of_nonneg hb0] at hS
  obtain ⟨hsub,n,hlo,hhi⟩ := mem_filter.mp hS
  have hreal : (b:ℝ)+(Q:ℝ)*t = a := by exact_mod_cast ha
  have low : (Q:ℝ)*x ≤ a := Int.le_ceil _
  have high : (a:ℝ) < (Q:ℝ)*x+1 := Int.ceil_lt_add_one _
  have hw : (Q:ℝ)*(1/(2:ℝ)^(m+5)) = 2 := by
    rw [hQ]; push_cast
    rw [show (2:ℝ)^(m+6) = 2^(m+5)*2 from pow_succ _ _]
    field_simp
  refine ⟨S,hsub,n+t,?_,?_⟩
  · apply le_of_mul_le_mul_left (a := (Q:ℝ)) _ hQr
    push_cast; linarith only [hlo,hreal,low]
  · apply le_of_mul_le_mul_left (a := (Q:ℝ)) _ hQr
    push_cast; linarith only [hhi,hreal,high,hw]

/-- At r=5t, the square-root fluctuation scale allows a factor strictly below 2^t
of slack while still covering the circle at resolution 2^(1-3t). -/
theorem three_fifths (t C : ℕ) (ht : 2 ≤ t) (hC : C < 2^t)
    (h : ∑ b ∈ range (2^(3*t)),
      (2^(2*t) - (bucket (5*t) (2^(3*t)) b).card)^4 ≤ C*2^(7*t)) :
    GapSieve.CoverAt (5*t) (3*t-6) := by
  apply cover_of_deficit (μ := 2^(2*t)) (2^(3*t)) (by congr 1; omega)
  have aux : C*2^(7*t) < 2^t*2^(7*t) := Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
  apply h.trans_lt
  apply aux.trans_eq
  rw [← pow_add, ← pow_mul]
  congr 1
  omega

end NormalNumbers.SqrtTwoRoutes.BinFourthMoment
