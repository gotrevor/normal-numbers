/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Scalar lemmas for the generic pair-window checker

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

Each lemma is abstract over reals or integers, so the list layer (`PairCertPoly`, `PairCertReal`)
supplies their arguments through eval and sum splitting.

* `affine_nonneg`: an affine inequality in `s` on a closed interval from two integer endpoint checks.
* `common_dyadic`, `abs_lower`: a shared dyadic factor, and the lower bound of a nonzero multiple.
* `absorb`, `piece_five`: the one mixed-sign resonant tie of the `δ = 1/8` cover (piece 5).
* `scales`: the base-2 log arithmetic of the `δ = 1/8` assembly (`D = 2^131080`).
* `nonzero_of_errors`: nonvanishing from a good part and two small errors.
* `square_correction`: the exact error of projecting `W = √(U² + 1 − X)` to `U`.
* `boundary_comparison`: an integer-power size comparison at `H^m = D T X^d` extends above it.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert



/-- After clearing positive denominators, two integer checks suffice for an
affine inequality on a closed real interval. -/
theorem affine_nonneg (m b p q P Q : ℤ) (hq : 0 < q) (hQ : 0 < Q)
    (lo : 0 ≤ m*p+b*q) (hi : 0 ≤ m*P+b*Q) {s : ℝ}
    (left : (p:ℝ) ≤ s*q) (right : s*Q ≤ P) : 0 ≤ (m:ℝ)*s+b := by
  have lo' : 0 ≤ (m:ℝ)*p+b*q := by exact_mod_cast lo
  have hi' : 0 ≤ (m:ℝ)*P+b*Q := by exact_mod_cast hi
  by_cases h : (0:ℝ) ≤ m
  · have gain := mul_le_mul_of_nonneg_left left h
    have pos : (0:ℝ)<q := by exact_mod_cast hq
    apply nonneg_of_mul_nonneg_left (b := (q:ℝ)) _ pos
    nlinarith only [lo',gain]
  · have gain := mul_le_mul_of_nonpos_left right (le_of_not_ge h)
    have pos : (0:ℝ)<Q := by exact_mod_cast hQ
    apply nonneg_of_mul_nonneg_left (b := (Q:ℝ)) _ pos
    nlinarith only [hi',gain]

/-- A list of signed integer terms with a shared dyadic factor can be
bounded using the absolute value of the whole nonzero sum. -/
theorem common_dyadic (ts : List (ℕ × ℤ)) (e : ℕ)
    (h : ∀ term ∈ ts, e ≤ term.1) :
    (2:ℤ)^e ∣ (ts.map (fun term => (2:ℤ)^term.1 * term.2)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    refine dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (h t (by simp))) _) ?_
    exact ih (fun term ht => h term (List.mem_cons_of_mem _ ht))

theorem abs_lower {z : ℤ} {e : ℕ} (hd : (2:ℤ)^e ∣ z) (hn : z≠0) : (2:ℤ)^e ≤ |z| := by
  obtain ⟨c,rfl⟩ := hd
  have hc : c ≠ 0 := by intro h; simp [h] at hn
  have one : (1:ℤ) ≤ |c| := by have := abs_pos.mpr hc; omega
  rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^e)]
  simpa using mul_le_mul_of_nonneg_left one (show (0:ℤ)≤2^e by positivity)



/-- The positive coefficient in the exceptional leading form is absorbed by its
two negative neighbors. The margin is relative to all three absolute terms. -/
theorem absorb {A B E : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hab : (3*E)^2 ≤ 16*A*B) : (A+B+E)/5 ≤ A+B-E := by
  have hs : (3*E)^2 ≤ (2*(A+B))^2 := by nlinarith [sq_nonneg (A-B)]
  have h : 3*E ≤ 2*(A+B) := by
    by_contra! hn
    have pos := mul_pos (sub_pos.mpr hn) (show 0 < 3*E+2*(A+B) by linarith)
    nlinarith
  linarith

theorem piece_five (z : ℝ) (hz : 0 ≤ z) :
    (25989120*z + 311424*z^3 + 3103744*z^2)/5 ≤
    25989120*z + 311424*z^3 - 3103744*z^2 := by
  apply absorb (by positivity) (by positivity)
  nlinarith only [show (0:ℝ) ≤ z^4 by positivity]

/-- Logarithms to base 2, before dividing by t. -/
theorem scales (h x t : ℝ) (hsmall : 2*h ≤ t+1) (hX : h ≤ x)
    (hlarge : 131080+t+8*x < 17*h) :
    32768 < t ∧ t/9 < x ∧ x < 15*t/16 ∧ (8*x+t)/17 < h ∧
    79 < t/236 ∧ 82 < 5*t/144 ∧ 82 < t := by
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- After factoring out the largest monomial, the two error terms divided by
2^54 are below 2^-82. The surviving good part is at least 2^-24/5. -/
theorem nonzero_of_errors (F G : ℝ)
    (hg : 1/(5*(2:ℝ)^24) ≤ |G|)
    (he : |F-G| ≤ (2:ℝ)^54*((1/(2:ℝ)^82)+(1/(2:ℝ)^82))) : F ≠ 0 := by
  rintro rfl
  simp only [zero_sub, abs_neg] at he
  norm_num at hg he
  linarith



/-- Pulling out the positive leading square root has an exact finite error term. -/
theorem square_correction (W U X P Q : ℝ) (hW : 0≤W) (hU : 0<U)
    (hsq : W^2=U^2+1-X) :
    |(P+W*Q)-(P+U*Q)| ≤ |1-X|/U^2 * |U*Q| := by
  have hden : 0 < W+U := by linarith
  have heq : (W-U)*(W+U) = 1-X := by nlinarith
  have h := congrArg abs heq
  rw [abs_mul,abs_of_pos hden] at h
  rw [show P+W*Q-(P+U*Q)=(W-U)*Q by ring,abs_mul,abs_mul,abs_of_pos hU]
  have bound : |W-U| *U ≤ |1-X| := by nlinarith [mul_nonneg (abs_nonneg (W-U)) hW]
  calc
    _ ≤ (|1-X|/U)*|Q| := mul_le_mul_of_nonneg_right ((le_div_iff₀ hU).mpr bound) (abs_nonneg _)
    _ = _ := by field_simp

/-- A two-variable polynomial comparison, at the boundary H^m = D T X^d,
extends to every H above it. All exponents in the comparison are integers. -/
theorem boundary_comparison (V H T X D : ℝ) (d i j m : ℕ)
    (hH : 0 ≤ H) (hT : 0 < T) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hregion : D*T*X^d ≤ H^m)
    (hbound : |V|^m < D^i*X^(d*i)*T^(i+2*j*m)) : |V| < H^i*T^(2*j) := by
  have hr := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hD hT.le) (pow_nonneg hX d)) hregion i
  have hh := mul_le_mul_of_nonneg_right hr (pow_nonneg hT.le (2*j*m))
  have shape : (D*T*X^d)^i*T^(2*j*m) = D^i*X^(d*i)*T^(i+2*j*m) := by
    rw [mul_pow,mul_pow,pow_add,pow_mul]; ring
  have shape' : (H^m)^i*T^(2*j*m)=(H^i*T^(2*j))^m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m i, pow_mul T]
  rw [shape,shape'] at hh
  by_contra! bad
  have opp := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hH _) (pow_nonneg hT.le _)) bad m
  linarith

end NormalNumbers.SqrtTwoRoutes.PairCert
