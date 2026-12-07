/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzSubspace
import NormalNumbers.ConjugateDrift.CollatzContracting

/-!
# The height-aware stammering rung: on contracting itineraries exponent `> 1` suffices

`CollatzStammer.SharpStammering` (a theorem under the Subspace and Ridout hypotheses,
`CollatzSubspace.sharpStammering_of_subspace`) bounds the third coordinate `P` of the Subspace
triple `(3^{t_U} 2ᵛ, 3^{t_U + t_V}, P)` by `2 · 2^{u + v} · 3^{t_U + t_V}`, which costs the threshold
`w > 1 + δ log₂ 3` on the repetition exponent.  The integer `P` is explicit
(`num b u v = 2ᵘ c_V - c_U (2ᵛ - 3^{t_V})`, with `c` the affine constants `cst`), and its true size
is what the Subspace Theorem charges.

* `rational_of_height_stammer` : **the master rung.**  Under Subspace + Ridout, if for arbitrarily
  long prefixes `U V` the itinerary has period `v` on `[u, u + ℓ)` and some `H` bounds `2^{u + v}`,
  the two `S`-units and `|num b u v|`, with `H^{1 + ε} ≤ 2^{u + ℓ}`, then an algebraic seed is
  rational.  (`SharpStammering` is the case `H = 2 · 2^{u + v} · 3^{t_U + t_V}`.)
* `WindowContracting b K` : on every window `[i, i + k)` both `3^{ones}` and the affine constant
  are at most `K 2ᵏ`.  `windowContracting_of_blockCover` : block-covered itineraries
  (`CollatzContracting.BlockCover`) are window-contracting.
* `rational_of_contracting_stammer` : **on a window-contracting itinerary the threshold is
  exponent `> 1`**, as for base-`b` expansions (Adamczewski-Bugeaud): stammers
  `u + v ≤ E (ℓ - v)` for arbitrarily long `U V` force an algebraic seed to be rational.
* `not_algebraic_of_blockCover_stammer` : a block-covered, stammering, not eventually periodic
  itinerary belongs to a transcendental 2-adic integer (under Subspace + Ridout).

**Mechanism.**  On a contracting window the orbit of `0` stays bounded, so `c ≤ K 2ᵏ` instead of
`2ᵏ 3ᵗ`; then `|P| ≤ 2 K² 2^{u + v}` and the height of the triple is `2^{u + v}` up to a constant.
The case of a degenerate plane (`c = 0`) fixes the block `(v, t_V)` and is closed by Ridout's
theorem for the pair `(3^{t_U} D, P)`, where `D = 2ᵛ - 3^{t_V}` is now a constant.

**Weight.**  Conditional on the two literature hypotheses.  Window-contracting itineraries have
ones-density below `log 2 / log 3` on every long window; a normal sequence is never
window-contracting (it contains long runs of `1`).  So this is a statement about a thin class of
non-normal sequences, the class on which the `3x + 1` conjugacy has the heights of the shift.
-/

namespace NormalNumbers.ConjugateDrift.CollatzHeight

open Filter Topology Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzSubspace NormalNumbers.ConjugateDrift.CollatzRational
  NormalNumbers.ConjugateDrift.CollatzContracting

/-! ### The affine constant and the numerator -/

/-- The affine constant of the window `[i, i + k)`:
`2ᵏ o (i + k) = 3ᵗ o i + cst b i k` (`affine_cst`). -/
def cst (b : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if b (i + k) then 3 * cst b i k + 2 ^ k else cst b i k

theorem cst_zero (b : ℕ → Bool) (i : ℕ) : cst b i 0 = 0 := rfl

theorem cst_succ (b : ℕ → Bool) (i k : ℕ) :
    cst b i (k + 1) = if b (i + k) then 3 * cst b i k + 2 ^ k else cst b i k := rfl

theorem affine_cst {R : Type*} [CommRing R] (o : ℕ → R) (b : ℕ → Bool)
    (horb : IsOrbit (3 : R) 1 o b) (i k : ℕ) :
    (2 : R) ^ k * o (i + k) = 3 ^ ones b i (i + k) * o i + cst b i k := by
  induction k with
  | zero => simp [ones_self, cst_zero]
  | succ k ih =>
    have hs := horb (i + k)
    rw [← add_assoc, ones_succ b (by omega), cst_succ]
    cases hb : b (i + k)
    · simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      rw [pow_succ, mul_assoc, hs]; exact ih
    · simp only [hb, if_true] at hs ⊢
      rw [pow_succ, mul_assoc, hs, pow_succ]; push_cast; linear_combination 3 * ih

theorem cst_le (b : ℕ → Bool) (i k : ℕ) : cst b i k ≤ 4 ^ k := by
  induction k with
  | zero => simp [cst_zero]
  | succ k ih =>
    rw [cst_succ]
    have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
    split_ifs <;> rw [pow_succ] <;> omega

theorem cst_add (b : ℕ → Bool) (i k m : ℕ) :
    cst b i (k + m) = 3 ^ ones b (i + k) (i + k + m) * cst b i k + 2 ^ k * cst b (i + k) m := by
  induction m with
  | zero => simp [ones_self, cst_zero]
  | succ m ih =>
    have e1 : cst b i (k + (m + 1)) =
        if b (i + k + m) then 3 * cst b i (k + m) + 2 ^ (k + m) else cst b i (k + m) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, cst_succ,
        show i + (k + m) = i + k + m by omega]
    have e2 : ones b (i + k) (i + k + (m + 1)) =
        ones b (i + k) (i + k + m) + if b (i + k + m) then 1 else 0 := by
      rw [show i + k + (m + 1) = (i + k + m) + 1 by omega, ones_succ b (by omega)]
    rw [e1, e2, cst_succ, ih]
    cases hb : b (i + k + m)
    · simp
    · simp only [if_true]; ring

theorem ones_le (b : ℕ → Bool) (i k : ℕ) : ones b i (i + k) ≤ k := by
  unfold ones
  calc _ ≤ (Finset.Ico i (i + k)).card := Finset.card_filter_le _ _
    _ = k := by simp

theorem ones_shift (b : ℕ → Bool) (s n : ℕ) :
    ones (fun j => b (s + j)) 0 n = ones b s (s + n) := by
  induction n with
  | zero => simp [ones_self]
  | succ n ih =>
    rw [ones_succ _ (Nat.zero_le n), ← add_assoc, ones_succ b (Nat.le_add_right s n), ih]

/-- The integer `P` of the Subspace triple of the stammer `(u, v)`. -/
def num (b : ℕ → Bool) (u v : ℕ) : ℤ :=
  2 ^ u * (cst b u v : ℤ) - (cst b 0 u : ℤ) * (2 ^ v - 3 ^ ones b u (u + v))

/-- The approximation carried by a stammer: `‖x (Y₁ - Y₂) - num‖₂ ≤ 2^{-(u + ℓ)}`. -/
theorem approx_num (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (u v ℓ : ℕ) (hvl : v ≤ ℓ) (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) :
    ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
        o 0 * ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2])‖
      ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
  have hU := affine_cst o b horb 0 u
  have hV := affine_cst o b horb u v
  simp only [zero_add] at hU
  have hdiff : ‖o u - o (u + v)‖ ≤ (2 : ℝ)⁻¹ ^ (ℓ - v) := by
    have := norm_sub_le_of_itinerary_eq (fun k => o (u + k)) (fun k => o (u + v + k))
      (fun k => b (u + k)) (fun k => b (u + v + k))
      (fun k => by simpa [add_assoc] using horb (u + k))
      (fun k => by simpa [add_assoc] using horb (u + v + k)) (ℓ - v)
      (fun k hk => by
        have := hper (u + k) (by omega) (by omega)
        rw [← this]; congr 1; omega)
    simpa using this
  have hid : o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
      o 0 * ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2]) =
      2 ^ u * 2 ^ v * (o u - o (u + v)) := by
    unfold num
    push_cast
    rw [pow_add]
    linear_combination (-(2 ^ v - 3 ^ ones b u (u + v) : ℤ_[2])) * hU + 2 ^ u * hV
  rw [hid, norm_mul, norm_mul, norm_two_pow', norm_two_pow',
    show u + ℓ = u + v + (ℓ - v) by omega, pow_add, pow_add]
  gcongr

/-! ### Real-power bookkeeping -/

theorem rpow_le_of_pow_le {H Q : ℝ} (hH : 0 ≤ H) (hQ : 0 ≤ Q) (n : ℕ) (hn : 0 < n)
    (h : H ^ (n + 1) ≤ Q ^ n) : H ^ (1 + 1 / (n : ℝ)) ≤ Q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc H ^ (1 + 1 / (n : ℝ)) = (H ^ (n + 1)) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH]
        congr 1
        push_cast
        field_simp
    _ ≤ (Q ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = Q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ, mul_one_div_cancel hn'.ne', Real.rpow_one]

/-! ### The two steps -/

/-- **Subspace step.**  The triple `(3^{t_U} 2ᵛ, 3^{t_U + t_V}, num)` of a stammer satisfies the
Subspace inequality as soon as `H` bounds its three coordinates and `H^{1 + ε} ≤ 2^{u + ℓ}`. -/
theorem height_step (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (ε : ℝ) (hε : 0 < ε) (u v ℓ : ℕ) (hvl : v ≤ ℓ)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) (H : ℝ)
    (h1 : (3 : ℝ) ^ ones b 0 u * 2 ^ v ≤ H)
    (h2 : (3 : ℝ) ^ (ones b 0 u + ones b u (u + v)) ≤ H)
    (h3 : |(num b u v : ℝ)| ≤ H) (hineq : H ^ (1 + ε) ≤ 2 ^ (u + ℓ)) :
    (|((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℚ) : ℝ) *
          (padicNorm 3 ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℚ) : ℝ)) *
        (|((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℝ)| *
          (padicNorm 2 ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℚ) : ℝ) *
          (padicNorm 3 ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℚ) : ℝ)) *
        (|(num b u v : ℝ)| * (padicNorm 3 (num b u v : ℚ) : ℝ) *
          ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
            o 0 * ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2])‖)
        ≤ (max (max |((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℝ)|
            |((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℝ)|) |(num b u v : ℝ)|) ^ (-ε) := by
  set tU := ones b 0 u with htU
  set tV := ones b u (u + v) with htV
  have happrox := approx_num o b horb u v ℓ hvl hper
  rw [← htU, ← htV] at happrox
  have pn : ∀ (p : ℕ) (q : ℚ), (0 : ℝ) ≤ (padicNorm p q : ℝ) := fun p q => by
    exact_mod_cast padicNorm.nonneg q
  have hP1 := S_unit_prod tU v
  have hP2 : |((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) = 1 := by
    have := S_unit_prod (tU + tV) 0
    simpa using this
  have hY1R : |((3 ^ tU * 2 ^ v : ℤ) : ℝ)| ≤ H := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact h1
  have hY2R : |((3 ^ (tU + tV) : ℤ) : ℝ)| ≤ H := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact h2
  have hY2one : (1 : ℝ) ≤ |((3 ^ (tU + tV) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have key := real_bound (ε := ε)
    (a := (|((3 ^ tU * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ)) *
      (|((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
        (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ)))
    (m1 := max |((3 ^ tU * 2 ^ v : ℤ) : ℝ)| |((3 ^ (tU + tV) : ℤ) : ℝ)|)
    (m2 := |(num b u v : ℝ)|)
    (e := ‖o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
      (num b u v : ℤ_[2])‖)
    (p3 := (padicNorm 3 (num b u v : ℚ) : ℝ))
    (A := 1) (B := H) (M := H) (Q := 2 ^ (u + ℓ)) hε
    (by rw [hP1, hP2]; norm_num) (by rw [hP1, hP2]; norm_num) (abs_nonneg _) h3 (norm_nonneg _)
    (by rw [← inv_pow]; exact happrox) (pn _ _) (by exact_mod_cast padicNorm.of_int _)
    (by rw [one_mul]) (le_trans hY2one (le_trans (le_max_right _ _) (le_max_left _ _)))
    (max_le (max_le hY1R hY2R) h3) hineq
  calc _ = (|((3 ^ tU * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ)) *
      (|((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
        (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ)) *
      (|(num b u v : ℝ)| *
        ‖o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
          (num b u v : ℤ_[2])‖ *
        (padicNorm 3 (num b u v : ℚ) : ℝ)) := by ring
    _ ≤ _ := key

/-- **Ridout step.**  The pair `(3^{t_U} D, num)`, `D = 2ᵛ - 3^{t_V}`, of a stammer satisfies
Ridout's inequality as soon as `C` bounds `2ᵛ 3^{t_V}`, `H` bounds `3^{t_U}` and `|num|`, and
`(C H)^{1 + ε} ≤ 2^{u + ℓ}`. -/
theorem height_ridout_step (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (ε : ℝ) (hε : 0 < ε) (u v ℓ : ℕ) (hv : 0 < v) (hvl : v ≤ ℓ)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) (H C : ℝ)
    (hC : (2 : ℝ) ^ v * 3 ^ ones b u (u + v) ≤ C) (h1 : (3 : ℝ) ^ ones b 0 u ≤ H)
    (h3 : |(num b u v : ℝ)| ≤ H) (hineq : (C * H) ^ (1 + ε) ≤ 2 ^ (u + ℓ)) :
    ∃ Y₁ Y₂ : ℤ, Y₁ ≠ 0 ∧ Odd Y₁ ∧
      ‖o 0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
      |(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ) *
          (|(Y₂ : ℝ)| * ‖o 0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ * (padicNorm 3 Y₂ : ℝ))
        ≤ (max |(Y₁ : ℝ)| |(Y₂ : ℝ)|) ^ (-ε) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set tU := ones b 0 u with htU
  set tV := ones b u (u + v) with htV
  set D : ℤ := 2 ^ v - 3 ^ tV with hD
  have hDodd : Odd D := Even.sub_odd (Int.even_pow.2 ⟨even_two, hv.ne'⟩) (Odd.pow (by decide))
  have hY1 : Odd (3 ^ tU * D) := Odd.mul (Odd.pow (by decide)) hDodd
  have hne : (3 ^ tU * D : ℤ) ≠ 0 := fun h => by rw [h] at hY1; exact absurd hY1 (by decide)
  have happrox0 := approx_num o b horb u v ℓ hvl hper
  rw [← htU, ← htV] at happrox0
  have happrox : ‖o 0 * ((3 ^ tU * D : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2])‖
      ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
    have e : o 0 * ((3 ^ tU * D : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2]) =
        o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
          (num b u v : ℤ_[2]) := by
      rw [hD]; push_cast; rw [pow_add]; ring
    rw [e]; exact happrox0
  refine ⟨3 ^ tU * D, num b u v, hne, hY1, happrox, ?_⟩
  have hDR : ((D : ℤ) : ℝ) = 2 ^ v - 3 ^ tV := by rw [hD]; push_cast; ring
  have h2v : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have h3V : (1 : ℝ) ≤ 3 ^ tV := one_le_pow₀ (by norm_num)
  have h3U : (1 : ℝ) ≤ 3 ^ tU := one_le_pow₀ (by norm_num)
  have hDabs : |((D : ℤ) : ℝ)| ≤ C := by
    refine le_trans ?_ hC
    rw [hDR, abs_le]; constructor <;> nlinarith
  have hC1 : (1 : ℝ) ≤ C := le_trans (by nlinarith) hC
  have hH1 : (1 : ℝ) ≤ H := h3U.trans h1
  have hp3 : padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) ≤ (3 : ℚ)⁻¹ ^ tU := by
    have h3 := padicNorm.padicNorm_p_of_prime (p := 3)
    push_cast at h3 ⊢
    rw [padicNorm.mul, padicNorm_pow, h3]
    exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int D)
  have hp3R : (padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) ≤ (3 : ℝ)⁻¹ ^ tU := by
    have := (Rat.cast_le (K := ℝ)).2 hp3
    rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this
    exact this
  have pn : ∀ (p : ℕ) (q : ℚ), (0 : ℝ) ≤ (padicNorm p q : ℝ) := fun p q => by
    exact_mod_cast padicNorm.nonneg q
  have hp2R : (padicNorm 2 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast padicNorm.of_int _
  have hY1R : |(((3 ^ tU * D : ℤ)) : ℝ)| = 3 ^ tU * |((D : ℤ) : ℝ)| := by
    push_cast; rw [abs_mul, abs_of_pos (by positivity)]
  apply real_bound hε (mul_nonneg (mul_nonneg (abs_nonneg _) (pn _ _)) (pn _ _)) (A := C) ?_
    (abs_nonneg _) h3 (norm_nonneg _) (Q := 2 ^ (u + ℓ)) (by rw [← inv_pow]; exact happrox)
    (pn _ _) (by exact_mod_cast padicNorm.of_int _) (le_refl (C * H)) ?_ ?_ hineq
  · rw [hY1R]
    calc 3 ^ tU * |((D : ℤ) : ℝ)| * (padicNorm 2 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) *
          (padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ)
        ≤ 3 ^ tU * |((D : ℤ) : ℝ)| * 1 * (3 : ℝ)⁻¹ ^ tU := by gcongr; exact pn _ _
      _ = |((D : ℤ) : ℝ)| := by rw [inv_pow]; field_simp
      _ ≤ _ := hDabs
  · have : (1 : ℝ) ≤ |(((3 ^ tU * D : ℤ)) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact this.trans (le_max_left _ _)
  · apply max_le
    · rw [hY1R]
      calc 3 ^ tU * |((D : ℤ) : ℝ)| ≤ H * C := by gcongr
        _ = C * H := mul_comm _ _
    · calc |(num b u v : ℝ)| ≤ H := h3
        _ ≤ C * H := le_mul_of_one_le_left (by linarith) hC1

/-- The endgame of Ridout's theorem: 2-adically convergent approximations with finitely many
ratios pin the limit down. -/
theorem rational_of_ridout_seq (hR : RidoutTwoThree) (x0 : ℤ_[2]) (halg : IsAlgebraic ℤ x0)
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ N : ℕ, ∃ Y₁ Y₂ : ℤ, Y₁ ≠ 0 ∧ Odd Y₁ ∧
      ‖x0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ N ∧
      |(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ) *
          (|(Y₂ : ℝ)| * ‖x0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ * (padicNorm 3 Y₂ : ℝ))
        ≤ (max |(Y₁ : ℝ)| |(Y₂ : ℝ)|) ^ (-ε)) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * x0 = (c : ℤ_[2]) := by
  obtain ⟨R, hRR⟩ := hR x0 halg ε hε
  set x : ℚ_[2] := (x0 : ℚ_[2])
  have hclaim : ∀ N : ℕ, ∃ ρ ∈ R, ‖x - (ρ : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ N := by
    intro N
    obtain ⟨Y₁, Y₂, h0, hodd, happ, hprod⟩ := h N
    refine ⟨(Y₂ : ℚ) / Y₁, hRR Y₁ Y₂ h0 hprod, ?_⟩
    have hY : (Y₁ : ℚ_[2]) ≠ 0 := by exact_mod_cast h0
    have hn1 : ‖(Y₁ : ℚ_[2])‖ = 1 := by
      have := norm_int_eq_one_of_odd hodd; rwa [PadicInt.norm_def, PadicInt.coe_intCast] at this
    have heq : x - (((Y₂ : ℚ) / Y₁ : ℚ) : ℚ_[2]) =
        ((x0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) / (Y₁ : ℚ_[2]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast]
      push_cast; field_simp; simp only [x]; ring
    rw [heq, norm_div, hn1, div_one, ← PadicInt.norm_def]
    exact happ
  have hx : ∃ ρ ∈ R, x = (ρ : ℚ_[2]) := by
    by_contra hne
    push Not at hne
    obtain ⟨ρ0, hρ0, -⟩ := hclaim 0
    obtain ⟨ρm, hρm, hmin⟩ := R.exists_min_image (fun ρ => ‖x - (ρ : ℚ_[2])‖) ⟨ρ0, hρ0⟩
    have hpos : 0 < ‖x - (ρm : ℚ_[2])‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne ρm hρm))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨ρ, hρ, hle⟩ := hclaim N
    exact absurd (lt_of_le_of_lt hle hN) (not_lt.2 (hmin ρ hρ))
  obtain ⟨ρ, -, hρ⟩ := hx
  refine ⟨ρ.den, ρ.num, by exact_mod_cast ρ.den_nz, ?_⟩
  apply Subtype.val_injective
  change (((ρ.den : ℤ) : ℤ_[2]) : ℚ_[2]) * x = (((ρ.num : ℤ) : ℤ_[2]) : ℚ_[2])
  rw [PadicInt.coe_intCast, PadicInt.coe_intCast, hρ]
  have hd : ((ρ.den : ℤ) : ℚ_[2]) ≠ 0 := by exact_mod_cast ρ.den_nz
  rw [Rat.cast_def]
  push_cast; field_simp

/-! ### The master rung -/

/-- **The height-aware stammering rung.**  Under the Subspace and Ridout hypotheses: if for
arbitrarily long prefixes `U V` the itinerary has period `v` on `[u, u + ℓ)` and a height `H`
(bounding `2^{u + v}`, the two `S`-units and `|num b u v|`) has `H^{1 + ε} ≤ 2^{u + ℓ}`, then an
algebraic seed is rational. -/
@[blueprint (title := "Height-aware stammering rung for 3x+1 (under Subspace + Ridout)")]
theorem rational_of_height_stammer (hS : SubspaceTwoThree) (hR : RidoutTwoThree) (o : ℕ → ℤ_[2])
    (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (ε : ℝ)
    (hε : 0 < ε)
    (hst : ∀ N : ℕ, ∃ (u v ℓ : ℕ) (H : ℝ), N ≤ u + v ∧ 0 < v ∧ v ≤ ℓ ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
      (2 : ℝ) ^ (u + v) ≤ H ∧ (3 : ℝ) ^ ones b 0 u * 2 ^ v ≤ H ∧
      (3 : ℝ) ^ (ones b 0 u + ones b u (u + v)) ≤ H ∧ |(num b u v : ℝ)| ≤ H ∧
      H ^ (1 + ε) ≤ 2 ^ (u + ℓ)) :
    IsRat (o 0) := by
  obtain ⟨W, hW0, hW⟩ := hS (o 0) halg ε hε
  -- every stammer lies on a plane of `W`
  obtain ⟨⟨a, b', c⟩, hwW, hall⟩ := exists_forall_of_finset W
    (fun (w : ℤ × ℤ × ℤ) (N : ℕ) => ∃ (u v ℓ : ℕ) (H : ℝ), N ≤ u + v ∧ 0 < v ∧ v ≤ ℓ ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
      (2 : ℝ) ^ (u + v) ≤ H ∧ (3 : ℝ) ^ ones b 0 u * 2 ^ v ≤ H ∧
      (3 : ℝ) ^ (ones b 0 u + ones b u (u + v)) ≤ H ∧ |(num b u v : ℝ)| ≤ H ∧
      H ^ (1 + ε) ≤ 2 ^ (u + ℓ) ∧
      w.1 * (3 ^ ones b 0 u * 2 ^ v) + w.2.1 * 3 ^ (ones b 0 u + ones b u (u + v)) +
        w.2.2 * num b u v = 0)
    (by
      rintro w N N' hNN' ⟨u, v, ℓ, H, hN, rest⟩
      exact ⟨u, v, ℓ, H, hNN'.trans hN, rest⟩)
    (by
      intro N
      obtain ⟨u, v, ℓ, H, hN, hv, hvl, hper, hH0, hH1, hH2, hH3, hineq⟩ := hst N
      have hprod := height_step o b horb ε hε u v ℓ hvl hper H hH1 hH2 hH3 hineq
      have hne : ((3 ^ ones b 0 u * 2 ^ v : ℤ), (3 ^ (ones b 0 u + ones b u (u + v)) : ℤ),
          num b u v) ≠ 0 := by
        intro h
        have h2 := congrArg (fun y : ℤ × ℤ × ℤ => y.2.1) h
        simp at h2
      obtain ⟨w, hw, hpl⟩ := hW _ _ _ hne hprod
      exact ⟨w, hw, u, v, ℓ, H, hN, hv, hvl, hper, hH0, hH1, hH2, hH3, hineq, hpl⟩)
  by_cases hc : c = 0
  · -- `c = 0`: the block `(v, t_V)` is fixed by `a 2ᵛ = -b' 3^{t_V}`; Ridout's theorem
    subst hc
    have hred : ∀ u v : ℕ, a * (3 ^ ones b 0 u * 2 ^ v) +
        b' * 3 ^ (ones b 0 u + ones b u (u + v)) = 0 →
        a * 2 ^ v = -(b' * 3 ^ ones b u (u + v)) := by
      intro u v hpl
      rw [pow_add] at hpl
      have h3 : (3 : ℤ) ^ ones b 0 u ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ h3
      linear_combination hpl
    have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      apply hW0
      obtain ⟨u, v, ℓ, H, -, -, -, -, -, -, -, -, -, hpl⟩ := hall 0
      have := hred u v (by simpa using hpl)
      have hb : b' = 0 := by
        have h3 : (3 : ℤ) ^ ones b u (u + v) ≠ 0 := pow_ne_zero _ (by norm_num)
        have : b' * 3 ^ ones b u (u + v) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right h3
      rw [hb] at hwW
      exact hwW
    obtain ⟨u₀, v₀, ℓ₀, H₀, -, hv₀, -, -, -, -, -, -, -, hpl₀⟩ := hall 0
    have e₀ := hred u₀ v₀ (by simpa using hpl₀)
    -- the constant `C₀ = 2^{v₀} 3^{t₀}` is absorbed by `H^{ε / 2}` for long stammers
    have hε2 : 0 < ε / 2 := by positivity
    set C₀ : ℝ := 2 ^ v₀ * 3 ^ ones b u₀ (u₀ + v₀) with hC₀
    have hC0 : 0 ≤ C₀ := by positivity
    have h1 : (1 : ℝ) < 2 ^ (ε / 2) := Real.one_lt_rpow (by norm_num) hε2
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (C₀ ^ (1 + ε / 2)) h1
    have hswap : ((2 : ℝ) ^ (ε / 2)) ^ n₀ = ((2 : ℝ) ^ n₀) ^ (ε / 2) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε / 2)) n₀, ← Real.rpow_natCast (2 : ℝ) n₀,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
    apply rational_of_ridout_seq hR (o 0) halg (ε / 2) hε2
    intro N
    obtain ⟨u, v, ℓ, H, hN, hv, hvl, hper, hH0, hH1, hH2, hH3, hineq, hpl⟩ := hall (max N n₀)
    have e := hred u v (by simpa using hpl)
    have hcross : (2 : ℤ) ^ v * 3 ^ ones b u₀ (u₀ + v₀) = 2 ^ v₀ * 3 ^ ones b u (u + v) := by
      apply mul_left_cancel₀ ha
      linear_combination (3 : ℤ) ^ ones b u₀ (u₀ + v₀) * e - (3 : ℤ) ^ ones b u (u + v) * e₀
    have hcrossN : 2 ^ v * 3 ^ ones b u₀ (u₀ + v₀) = 2 ^ v₀ * 3 ^ ones b u (u + v) := by
      exact_mod_cast hcross
    obtain ⟨hvv, htt⟩ := pow_two_three_inj hcrossN
    subst hvv
    have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH0
    have hHn : (2 : ℝ) ^ n₀ ≤ H :=
      (pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) hN)).trans hH0
    have hCH : C₀ ^ (1 + ε / 2) ≤ H ^ (ε / 2) := by
      refine hn₀.le.trans ?_
      rw [hswap]
      exact Real.rpow_le_rpow (by positivity) hHn hε2.le
    have hineq' : (C₀ * H) ^ (1 + ε / 2) ≤ 2 ^ (u + ℓ) := by
      rw [Real.mul_rpow hC0 hHpos.le]
      calc C₀ ^ (1 + ε / 2) * H ^ (1 + ε / 2) ≤ H ^ (ε / 2) * H ^ (1 + ε / 2) :=
            mul_le_mul_of_nonneg_right hCH (by positivity)
        _ = H ^ (1 + ε) := by
            rw [← Real.rpow_add hHpos]
            congr 1
            ring
        _ ≤ 2 ^ (u + ℓ) := hineq
    have h3U : (3 : ℝ) ^ ones b 0 u ≤ H := by
      have h2v : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
      exact (le_mul_of_one_le_right (by positivity) h2v).trans hH1
    obtain ⟨Y₁, Y₂, hY0, hodd, happ, hprod⟩ := height_ridout_step o b horb (ε / 2) hε2 u v ℓ hv
      hvl hper H C₀ (by rw [hC₀, htt]) h3U hH3 hineq'
    refine ⟨Y₁, Y₂, hY0, hodd, ?_, hprod⟩
    exact happ.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by have := le_max_left N n₀; omega))
  · -- `c ≠ 0`
    apply rational_of_plane_c (o 0) a b' c hc
    intro N
    obtain ⟨u, v, ℓ, H, hN, hv, hvl, hper, -, -, -, -, -, hpl⟩ := hall N
    exact ⟨ones b 0 u, ones b u (u + v), v, u + ℓ, num b u v, by omega, hv, ones_le b u v,
      approx_num o b horb u v ℓ hvl hper, by omega, hpl⟩

/-! ### Window-contracting itineraries -/

/-- On every window `[i, i + k)` the multiplier `3ᵗ` and the affine constant are at most
`K 2ᵏ`. -/
def WindowContracting (b : ℕ → Bool) (K : ℕ) : Prop :=
  ∀ i k, 3 ^ ones b i (i + k) ≤ K * 2 ^ k ∧ cst b i k ≤ K * 2 ^ k

theorem pow_aux (K E m g : ℕ) (hE : 0 < E) (hm : m ≤ E * g) (hg : 6 * K ^ 2 ≤ g) :
    (2 * K ^ 2 * 2 ^ m) ^ (2 * E + 1) ≤ (2 ^ (m + g)) ^ (2 * E) := by
  have h1 : 2 * K ^ 2 ≤ 2 ^ (2 * K ^ 2) := (Nat.lt_two_pow_self).le
  have hexp : 2 * K ^ 2 * (2 * E + 1) + m * (2 * E + 1) ≤ (m + g) * (2 * E) := by
    have h2 : 2 * K ^ 2 * (2 * E + 1) ≤ 6 * K ^ 2 * E := by nlinarith
    have h3 : 6 * K ^ 2 * E ≤ g * E := Nat.mul_le_mul_right E hg
    nlinarith
  calc (2 * K ^ 2 * 2 ^ m) ^ (2 * E + 1)
      = (2 * K ^ 2) ^ (2 * E + 1) * 2 ^ (m * (2 * E + 1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 ^ (2 * K ^ 2)) ^ (2 * E + 1) * 2 ^ (m * (2 * E + 1)) := by gcongr
    _ = 2 ^ (2 * K ^ 2 * (2 * E + 1) + m * (2 * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + g) * (2 * E)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ (m + g)) ^ (2 * E) := by rw [pow_mul]

/-- **Exponent `> 1` suffices on window-contracting itineraries.**  Under Subspace + Ridout: if a
window-contracting itinerary of an algebraic 2-adic integer has, for arbitrarily long prefixes
`U V`, period `v` on `[u, u + ℓ)` with `u + v ≤ E (ℓ - v)`, the point is rational. -/
@[blueprint (title := "Stammering window-contracting 3x+1 itineraries: algebraic implies rational")]
theorem rational_of_contracting_stammer (hS : SubspaceTwoThree) (hR : RidoutTwoThree)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (K : ℕ) (hK : WindowContracting b K) (E : ℕ) (hE : 0 < E)
    (hst : ∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧ u + v ≤ E * (ℓ - v)) :
    IsRat (o 0) := by
  have hK1 : 1 ≤ K := by simpa [ones_self] using (hK 0 0).1
  have hE2 : 0 < 2 * E := by omega
  refine rational_of_height_stammer hS hR o b horb halg (1 / ((2 * E : ℕ) : ℝ)) (by positivity)
    (fun N => ?_)
  obtain ⟨u, v, ℓ, hN, hv, hper, hE'⟩ := hst (max N (6 * K ^ 2 * E + 1))
  have hNN : N ≤ u + v := (le_max_left _ _).trans hN
  have hbig : 6 * K ^ 2 * E + 1 ≤ u + v := (le_max_right _ _).trans hN
  have hg : 6 * K ^ 2 ≤ ℓ - v := by
    by_contra hcon
    push Not at hcon
    have : E * (ℓ - v) ≤ E * (6 * K ^ 2) := Nat.mul_le_mul_left E hcon.le
    nlinarith
  have hvl : v ≤ ℓ := by
    by_contra hcon
    have : ℓ - v = 0 := by omega
    rw [this] at hE'
    omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h2uv : (0 : ℝ) < 2 ^ (u + v) := by positivity
  have hK2 : (1 : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by nlinarith
  have hKK : (K : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by nlinarith
  refine ⟨u, v, ℓ, 2 * K ^ 2 * 2 ^ (u + v), hNN, hv, hvl, hper, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_left h2uv.le hK2
  · have h := (hK 0 u).1
    simp only [zero_add] at h
    have hr : (3 : ℝ) ^ ones b 0 u ≤ K * 2 ^ u := by exact_mod_cast h
    calc (3 : ℝ) ^ ones b 0 u * 2 ^ v ≤ K * 2 ^ u * 2 ^ v := by gcongr
      _ = K * 2 ^ (u + v) := by rw [pow_add]; ring
      _ ≤ 2 * K ^ 2 * 2 ^ (u + v) := mul_le_mul_of_nonneg_right hKK h2uv.le
  · have h := (hK 0 (u + v)).1
    simp only [zero_add] at h
    rw [← ones_add b (Nat.zero_le u) (Nat.le_add_right u v)] at h
    have hr : (3 : ℝ) ^ (ones b 0 u + ones b u (u + v)) ≤ K * 2 ^ (u + v) := by exact_mod_cast h
    exact hr.trans (mul_le_mul_of_nonneg_right hKK h2uv.le)
  · have hcV : ((cst b u v : ℕ) : ℝ) ≤ K * 2 ^ v := by exact_mod_cast (hK u v).2
    have hcU : ((cst b 0 u : ℕ) : ℝ) ≤ K * 2 ^ u := by exact_mod_cast (hK 0 u).2
    have h3V : (3 : ℝ) ^ ones b u (u + v) ≤ K * 2 ^ v := by exact_mod_cast (hK u v).1
    have h2v : (0 : ℝ) < 2 ^ v := by positivity
    have h2u : (0 : ℝ) < 2 ^ u := by positivity
    have h3V0 : (0 : ℝ) < 3 ^ ones b u (u + v) := by positivity
    have hD : |(2 : ℝ) ^ v - 3 ^ ones b u (u + v)| ≤ K * 2 ^ v := by
      rw [abs_le]; constructor <;> nlinarith
    have hc0 : (0 : ℝ) ≤ (cst b 0 u : ℕ) := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ (cst b u v : ℕ) := Nat.cast_nonneg _
    have e : (num b u v : ℝ) = 2 ^ u * ((cst b u v : ℕ) : ℝ) -
        ((cst b 0 u : ℕ) : ℝ) * (2 ^ v - 3 ^ ones b u (u + v)) := by
      unfold num; push_cast; ring
    rw [e]
    calc |2 ^ u * ((cst b u v : ℕ) : ℝ) - ((cst b 0 u : ℕ) : ℝ) * (2 ^ v - 3 ^ ones b u (u + v))|
        ≤ |2 ^ u * ((cst b u v : ℕ) : ℝ)| +
          |((cst b 0 u : ℕ) : ℝ) * (2 ^ v - 3 ^ ones b u (u + v))| := abs_sub _ _
      _ = 2 ^ u * ((cst b u v : ℕ) : ℝ) +
          ((cst b 0 u : ℕ) : ℝ) * |(2 : ℝ) ^ v - 3 ^ ones b u (u + v)| := by
          rw [abs_mul, abs_mul, abs_of_pos h2u, abs_of_nonneg hc1, abs_of_nonneg hc0]
      _ ≤ 2 ^ u * (K * 2 ^ v) + (K * 2 ^ u) * (K * 2 ^ v) := by gcongr
      _ = (K + K ^ 2) * 2 ^ (u + v) := by rw [pow_add]; ring
      _ ≤ 2 * K ^ 2 * 2 ^ (u + v) := by
          have : (K : ℝ) ≤ K ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (by linarith) h2uv.le
  · have hnat := pow_aux K E (u + v) (ℓ - v) hE hE' hg
    rw [show u + v + (ℓ - v) = u + ℓ by omega] at hnat
    have hreal : ((2 : ℝ) * K ^ 2 * 2 ^ (u + v)) ^ (2 * E + 1) ≤ ((2 : ℝ) ^ (u + ℓ)) ^ (2 * E) := by
      exact_mod_cast hnat
    exact rpow_le_of_pow_le (by positivity) (by positivity) (2 * E) hE2 hreal

/-! ### Block-covered itineraries are window-contracting -/

theorem Blocky.split {L : ℕ} {w : List Bool} (hw : Blocky L w) :
    ∀ i ≤ w.length, ∃ w₁ w₂ : List Bool, w = w₁ ++ w₂ ∧ Blocky L w₂ ∧ i ≤ w₁.length ∧
      w₁.length ≤ i + L := by
  induction hw with
  | nil =>
    intro i hi
    exact ⟨[], [], rfl, Blocky.nil, by simpa using hi, by simp⟩
  | cons β w hβ hc hw ih =>
    intro i hi
    rcases Nat.le_total i β.length with h | h
    · exact ⟨β, w, rfl, hw, h, by omega⟩
    · obtain ⟨w₁, w₂, e, hb, h1, h2⟩ := ih (i - β.length) (by simp at hi; omega)
      refine ⟨β ++ w₁, w₂, by rw [e, List.append_assoc], hb, ?_, ?_⟩ <;>
        simp only [List.length_append] <;> omega

/-- Reading a blocky word from a block boundary `s`: `3^{ones} ≤ 3^L 2ᵏ` on every prefix. -/
theorem ones_blocky {L : ℕ} {w : List Bool} (hw : Blocky L w) (b : ℕ → Bool) :
    ∀ s, (∀ j < w.length, b (s + j) = w.getD j false) → ∀ k ≤ w.length,
      3 ^ ones b s (s + k) ≤ 3 ^ L * 2 ^ k := by
  induction hw with
  | nil =>
    intro s _ k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [ones_self]
    exact Nat.one_le_pow _ _ (by norm_num)
  | cons β w hβ hc _ ih =>
    intro s hb k hk
    rcases Nat.le_total k β.length with hkβ | hkβ
    · calc 3 ^ ones b s (s + k) ≤ 3 ^ L :=
            Nat.pow_le_pow_right (by norm_num) ((ones_le b s k).trans (hkβ.trans hβ))
        _ ≤ 3 ^ L * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    · have hread : ∀ i < (β ++ w).length, (fun j => b (s + j)) i = (β ++ w).getD i false :=
        fun i hi => hb i hi
      have hβc : ones b s (s + β.length) = β.count true := by
        rw [← ones_shift, ones_of_agree (fun j => b (s + j)) β w hread]
      have hb' : ∀ j < w.length, b (s + β.length + j) = w.getD j false := by
        intro j hj
        rw [add_assoc, hb (β.length + j) (by simp; omega),
          List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have h := ih (s + β.length) hb' (k - β.length) (by simp at hk; omega)
      have hsplit := ones_add b (Nat.le_add_right s β.length) (by omega : s + β.length ≤ s + k)
      rw [show s + β.length + (k - β.length) = s + k by omega] at h
      rw [← hsplit, hβc, pow_add]
      calc 3 ^ β.count true * 3 ^ ones b (s + β.length) (s + k)
          ≤ 2 ^ β.length * (3 ^ L * 2 ^ (k - β.length)) := Nat.mul_le_mul hc.le h
        _ = 3 ^ L * 2 ^ k := by
            rw [show k = β.length + (k - β.length) by omega, pow_add]
            rw [show β.length + (k - β.length) - β.length = k - β.length by omega]
            ring

/-- Reading a blocky word from a block boundary at distance `n` from the window start `s₀`:
the affine constant stays below `(12^L + 4^L) 2^{n + k}`. -/
theorem cst_blocky {L : ℕ} {w : List Bool} (hw : Blocky L w) (b : ℕ → Bool) :
    ∀ s₀ n, (∀ j < w.length, b (s₀ + n + j) = w.getD j false) → cst b s₀ n ≤ 4 ^ L * 2 ^ n →
      ∀ k ≤ w.length, cst b s₀ (n + k) ≤ (12 ^ L + 4 ^ L) * 2 ^ (n + k) := by
  induction hw with
  | nil =>
    intro s₀ n _ hinv k hk
    obtain rfl : k = 0 := by simpa using hk
    rw [add_zero]
    exact hinv.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | cons β w hβ hc _ ih =>
    intro s₀ n hb hinv k hk
    have h12 : (12 : ℕ) ^ L = 3 ^ L * 4 ^ L := by rw [← mul_pow]; norm_num
    rcases Nat.le_total k β.length with hkβ | hkβ
    · have hkL := hkβ.trans hβ
      rw [cst_add]
      have h3 : 3 ^ ones b (s₀ + n) (s₀ + n + k) ≤ 3 ^ L :=
        Nat.pow_le_pow_right (by norm_num) ((ones_le b _ k).trans hkL)
      have h4 : cst b (s₀ + n) k ≤ 4 ^ L :=
        (cst_le b _ k).trans (Nat.pow_le_pow_right (by norm_num) hkL)
      have h2 : 2 ^ n ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n k)
      calc 3 ^ ones b (s₀ + n) (s₀ + n + k) * cst b s₀ n + 2 ^ n * cst b (s₀ + n) k
          ≤ 3 ^ L * (4 ^ L * 2 ^ n) + 2 ^ n * 4 ^ L :=
            Nat.add_le_add (Nat.mul_le_mul h3 hinv) (Nat.mul_le_mul_left _ h4)
        _ = (12 ^ L + 4 ^ L) * 2 ^ n := by rw [h12]; ring
        _ ≤ (12 ^ L + 4 ^ L) * 2 ^ (n + k) := Nat.mul_le_mul_left _ h2
    · have hread : ∀ i < (β ++ w).length,
          (fun j => b (s₀ + n + j)) i = (β ++ w).getD i false := fun i hi => hb i hi
      have hβc : ones b (s₀ + n) (s₀ + n + β.length) = β.count true := by
        rw [← ones_shift, ones_of_agree (fun j => b (s₀ + n + j)) β w hread]
      have hinv' : cst b s₀ (n + β.length) ≤ 4 ^ L * 2 ^ (n + β.length) := by
        rw [cst_add, hβc]
        have h4 : cst b (s₀ + n) β.length ≤ 4 ^ L :=
          (cst_le b _ _).trans (Nat.pow_le_pow_right (by norm_num) hβ)
        have hc' : 3 ^ β.count true + 1 ≤ 2 ^ β.length := hc
        calc 3 ^ β.count true * cst b s₀ n + 2 ^ n * cst b (s₀ + n) β.length
            ≤ 3 ^ β.count true * (4 ^ L * 2 ^ n) + 2 ^ n * 4 ^ L :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hinv) (Nat.mul_le_mul_left _ h4)
          _ = (3 ^ β.count true + 1) * (4 ^ L * 2 ^ n) := by ring
          _ ≤ 2 ^ β.length * (4 ^ L * 2 ^ n) := Nat.mul_le_mul_right _ hc'
          _ = 4 ^ L * 2 ^ (n + β.length) := by rw [pow_add]; ring
      have hb' : ∀ j < w.length, b (s₀ + (n + β.length) + j) = w.getD j false := by
        intro j hj
        rw [show s₀ + (n + β.length) + j = s₀ + n + (β.length + j) by omega,
          hb (β.length + j) (by simp; omega),
          List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have h := ih s₀ (n + β.length) hb' hinv' (k - β.length) (by simp at hk; omega)
      rwa [show n + β.length + (k - β.length) = n + k by omega] at h

/-- **Block-covered itineraries are window-contracting.** -/
theorem windowContracting_of_blockCover (b : ℕ → Bool) (L : ℕ) (hcov : BlockCover b L) :
    WindowContracting b (9 ^ L + 12 ^ L + 4 ^ L) := by
  intro i k
  obtain ⟨w, hw, hlen, hb⟩ := hcov (i + k)
  obtain ⟨w₁, w₂, e, hw₂, hi1, hi2⟩ := Blocky.split hw i (by omega)
  have hlen' : i + k ≤ w₁.length + w₂.length := by rw [e] at hlen; simpa using hlen
  -- `b` reads `w₂` from `|w₁|`
  have hb₂ : ∀ j < w₂.length, b (w₁.length + j) = w₂.getD j false := by
    intro j hj
    rw [hb (w₁.length + j) (by rw [e]; simp; omega), e,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨p, hp⟩ : ∃ p, w₁.length = i + p := ⟨w₁.length - i, by omega⟩
  have hpL : p ≤ L := by omega
  have h9 : (9 : ℕ) ^ L = 3 ^ L * 3 ^ L := by rw [← mul_pow]; norm_num
  have h2k : 0 < 2 ^ k := by positivity
  have hKa : 9 ^ L ≤ 9 ^ L + 12 ^ L + 4 ^ L := by rw [add_assoc]; exact Nat.le_add_right _ _
  have hKb : 4 ^ L ≤ 9 ^ L + 12 ^ L + 4 ^ L := Nat.le_add_left _ _
  have hKc : 12 ^ L + 4 ^ L ≤ 9 ^ L + 12 ^ L + 4 ^ L := by
    rw [add_assoc]; exact Nat.le_add_left _ _
  rcases Nat.le_total k p with hkp | hkp
  · -- the window lies inside the first (partial) block
    have hkL := hkp.trans hpL
    constructor
    · calc 3 ^ ones b i (i + k) ≤ 3 ^ L :=
            Nat.pow_le_pow_right (by norm_num) ((ones_le b i k).trans hkL)
        _ ≤ 9 ^ L := by rw [h9]; exact Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ (9 ^ L + 12 ^ L + 4 ^ L) * 2 ^ k := by
            calc 9 ^ L ≤ 9 ^ L + 12 ^ L + 4 ^ L := hKa
              _ ≤ _ := Nat.le_mul_of_pos_right _ h2k
    · calc cst b i k ≤ 4 ^ L := (cst_le b i k).trans (Nat.pow_le_pow_right (by norm_num) hkL)
        _ ≤ 9 ^ L + 12 ^ L + 4 ^ L := hKb
        _ ≤ _ := Nat.le_mul_of_pos_right _ h2k
  · obtain ⟨k', rfl⟩ : ∃ k', k = p + k' := ⟨k - p, by omega⟩
    have hk' : k' ≤ w₂.length := by omega
    rw [hp] at hb₂
    constructor
    · have h1 := ones_blocky hw₂ b (i + p) hb₂ k' hk'
      have hsplit := ones_add b (Nat.le_add_right i p) (by omega : i + p ≤ i + (p + k'))
      rw [← hsplit, pow_add, show i + (p + k') = i + p + k' by omega]
      have h3 : 3 ^ ones b i (i + p) ≤ 3 ^ L :=
        Nat.pow_le_pow_right (by norm_num) ((ones_le b i p).trans hpL)
      calc 3 ^ ones b i (i + p) * 3 ^ ones b (i + p) (i + p + k')
          ≤ 3 ^ L * (3 ^ L * 2 ^ k') := Nat.mul_le_mul h3 h1
        _ = 9 ^ L * 2 ^ k' := by rw [h9]; ring
        _ ≤ (9 ^ L + 12 ^ L + 4 ^ L) * 2 ^ (p + k') :=
            Nat.mul_le_mul hKa (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
    · have hinv : cst b i p ≤ 4 ^ L * 2 ^ p :=
        ((cst_le b i p).trans (Nat.pow_le_pow_right (by norm_num) hpL)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      have h1 := cst_blocky hw₂ b i p hb₂ hinv k' hk'
      exact h1.trans (Nat.mul_le_mul_right _ hKc)

/-! ### The theorems on block-covered itineraries -/

/-- Under Subspace + Ridout, a block-covered stammering itinerary of an algebraic 2-adic integer
belongs to a rational. -/
theorem rational_of_blockCover_stammer (hS : SubspaceTwoThree) (hR : RidoutTwoThree)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (L : ℕ) (hcov : BlockCover b L) (E : ℕ) (hE : 0 < E)
    (hst : ∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧ u + v ≤ E * (ℓ - v)) :
    IsRat (o 0) :=
  rational_of_contracting_stammer hS hR o b horb halg _
    (windowContracting_of_blockCover b L hcov) E hE hst

/-- **Block-covered, stammering, not eventually periodic itineraries are transcendental**, under
the Subspace and Ridout hypotheses: no algebraic 2-adic integer has such a `3x + 1` itinerary.
The threshold is any repetition exponent above `1`. -/
@[blueprint (title := "Contracting stammering aperiodic 3x+1 itineraries are transcendental (under Subspace + Ridout)")]
theorem not_algebraic_of_blockCover_stammer (hS : SubspaceTwoThree) (hR : RidoutTwoThree)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (L : ℕ)
    (hcov : BlockCover b L) (E : ℕ) (hE : 0 < E)
    (hst : ∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧ u + v ≤ E * (ℓ - v))
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : ¬ IsAlgebraic ℤ (o 0) :=
  fun halg => not_isRat_of_blockCover o b horb L hcov hap
    (rational_of_blockCover_stammer hS hR o b horb halg L hcov E hE hst)

end NormalNumbers.ConjugateDrift.CollatzHeight
