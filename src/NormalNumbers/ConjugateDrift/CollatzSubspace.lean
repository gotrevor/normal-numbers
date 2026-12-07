/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzStammer
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# The sharp stammering rung for `3x + 1`, from the `p`-adic Subspace Theorem

`CollatzStammer.rational_of_stammers` moves the Adamczewski-Bugeaud stammering argument from the
binary shift to the `3x + 1` map with Ridout's theorem as input.  Ridout treats only the factor
`3^{t_U}` of the denominator as an `S`-unit and pays for `D = 2ᵛ - 3^{t_V}` in full, so its
threshold is `(2 · 2^{u + 2v} · 3^{t_U + 2 t_V})^{1 + ε} ≤ 2^{u + ℓ}`.  The three-variable
`p`-adic Subspace Theorem sees `D` as a difference of two `S`-units and removes that cost:
`CollatzStammer.SharpStammering` asks only `(2 · 2^{u + v} · 3^{t_U + t_V})^{1 + ε} ≤ 2^{u + ℓ}`,
i.e. `w > 1 + δ log₂ 3` repetitions of a block with a fraction `δ` of odd steps, against
`w > 2 + 2 δ log₂ 3` for Ridout.

**The argument** (`sharpStammering_of_subspace`).  A stammer `U V V ⋯` (lengths `u`, `v`,
window `ℓ`) gives the integer triple `Y = (3^{t_U} 2ᵛ, 3^{t_U + t_V}, P)` with
`‖x (Y₁ - Y₂) - Y₃‖₂ ≤ 2^{-(u + ℓ)}` (`sharp_step`).  `Y₁` and `Y₂` are `S`-units, so their
contributions to the Subspace product are `1`, and the product is at most
`|P| 2^{-(u + ℓ)} ≤ H(Y)^{-ε}`.  The Subspace Theorem puts all such `Y` on finitely many planes;
one plane `a Y₁ + b Y₂ + c Y₃ = 0` carries arbitrarily long stammers (`exists_forall_of_finset`).
* `c ≠ 0`: `‖(c x + a) 2ᵛ + (b - c x) 3^{t_V}‖₂ ≤ 2^{-(u + ℓ)}`.  If `v` is unbounded along the
  stammers, `b = c x`; if bounded, one pair `(v, t_V)` recurs and the fixed number
  `(c x + a) 2ᵛ + (b - c x) 3^{t_V}` vanishes, with `c (2ᵛ - 3^{t_V}) ≠ 0` (odd).  Either way `x`
  is rational (`rational_of_plane_c`).
* `c = 0`: `a 2ᵛ = -b 3^{t_V}` fixes `(v, t_V)` (`pow_two_three_inj`); with the block fixed the
  sharp threshold implies Ridout's for large `u`, and `rational_of_stammers` applies
  (`rational_of_plane_ab`).

**Role.**  The first rung of `CollatzRational.IrrationalCollatzBorel` at its sharp threshold.  The
input passes the characteristic-2 sibling test of `CharTwoCollatz`: Roth's theorem, hence the
Subspace Theorem, fails over `𝔽_p(X)` (Mahler's series `∑ X^{-p^i}`), so this rung consumes a carry.

**Weight.**  A conditional theorem with literature inputs as hypotheses.  It rules out itineraries
with long initial repetitions only: zero entropy, far from normality.
-/

namespace NormalNumbers.ConjugateDrift.CollatzSubspace

open Filter Topology Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer

/-- **Schlickewei's `p`-adic Subspace Theorem in three variables, `S = {∞, 2, 3}`, for the forms of
the `3x + 1` stammering problem**, as a literature hypothesis (Schlickewei 1977, *Arch. Math.* 29;
the form with finitely many exceptional subspaces, e.g. Bombieri-Gubler, *Heights in Diophantine
Geometry*, Theorem 7.2.2 for `K = ℚ`).  The forms are `Y₁, Y₂, Y₃` at `∞` and at `3`, and
`Y₁, Y₂, x Y₁ - x Y₂ - Y₃` at `2`; they are linearly independent (determinant `-1`) and have
algebraic coefficients when `x` is algebraic.  The integer solutions of
`∏_{v ∈ S} ∏ᵢ |Lᵢ,ᵥ(Y)|ᵥ ≤ H(Y)^{-ε}`, `H = max |Yᵢ|`, lie on finitely many planes through `0`.

Transcription: a specialization (three fixed forms, `K = ℚ`, height the max norm), so weaker
than the theorem.  The step that most needs an expert check is the normalization: `‖·‖` on
`ℤ_[2]` and `padicNorm` are the standard absolute values `|p|_p = p⁻¹`, and the theorem is stated
with the product over `v ∈ S` of the absolute values of `n` forms each, with no extra degree
exponent since `K = ℚ`. -/
def SubspaceTwoThree : Prop :=
  ∀ x : ℤ_[2], IsAlgebraic ℤ x → ∀ ε : ℝ, 0 < ε →
    ∃ W : Finset (ℤ × ℤ × ℤ), (0 : ℤ × ℤ × ℤ) ∉ W ∧
      ∀ Y₁ Y₂ Y₃ : ℤ, (Y₁, Y₂, Y₃) ≠ 0 →
        (|(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ)) *
          (|(Y₂ : ℝ)| * (padicNorm 2 Y₂ : ℝ) * (padicNorm 3 Y₂ : ℝ)) *
          (|(Y₃ : ℝ)| * (padicNorm 3 Y₃ : ℝ) *
            ‖x * (Y₁ : ℤ_[2]) - x * (Y₂ : ℤ_[2]) - (Y₃ : ℤ_[2])‖)
          ≤ (max (max |(Y₁ : ℝ)| |(Y₂ : ℝ)|) |(Y₃ : ℝ)|) ^ (-ε) →
        ∃ w ∈ W, w.1 * Y₁ + w.2.1 * Y₂ + w.2.2 * Y₃ = 0

/-- Pigeonhole over a finite set of labels: if every `N` has a label `s ∈ S` with `P s N`, and
`P s` is antitone in `N`, one label works for every `N`. -/
theorem exists_forall_of_finset {α : Type*} (S : Finset α) (P : α → ℕ → Prop)
    (hmono : ∀ s N N', N' ≤ N → P s N → P s N') (h : ∀ N, ∃ s ∈ S, P s N) :
    ∃ s ∈ S, ∀ N, P s N := by
  classical
  by_contra hcon
  push Not at hcon
  choose! M hM using hcon
  obtain ⟨s, hs, hP⟩ := h (S.sup M)
  exact hM s hs (hmono s _ _ (Finset.le_sup hs) hP)

/-- `2ᵛ 3^{t'} = 2^{v'} 3ᵗ` forces `v = v'` and `t = t'`. -/
theorem pow_two_three_inj {v t v' t' : ℕ} (h : 2 ^ v * 3 ^ t' = 2 ^ v' * 3 ^ t) :
    v = v' ∧ t = t' := by
  have h2 : padicValNat 2 (2 ^ v * 3 ^ t') = padicValNat 2 (2 ^ v' * 3 ^ t) := by rw [h]
  have hc : ∀ s, padicValNat 2 (3 ^ s) = 0 := fun s =>
    padicValNat.eq_zero_of_not_dvd (by
      intro hd
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)
      omega)
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity)
    (by positivity), padicValNat.prime_pow, padicValNat.prime_pow, hc, hc] at h2
  simp only [add_zero] at h2
  subst h2
  refine ⟨rfl, ?_⟩
  have h3 : 3 ^ t' = 3 ^ t := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3).symm

theorem norm_two_pow' (n : ℕ) : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ)⁻¹ ^ n := by
  have := PadicInt.norm_p_pow (p := 2) n
  simp at this ⊢
  rw [this]

theorem eq_zero_of_norm_le (y : ℤ_[2]) (h : ∀ N : ℕ, ‖y‖ ≤ (2 : ℝ)⁻¹ ^ N) : y = 0 := by
  by_contra hne
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact absurd (h N) (not_le.2 hN)

theorem norm_sub_le_max' (y w : ℤ_[2]) : ‖y - w‖ ≤ max ‖y‖ ‖w‖ := by
  rw [sub_eq_add_neg, ← norm_neg w]
  exact PadicInt.nonarchimedean _ _

/-- An `S`-unit `3ᵗ 2ᵛ` contributes `1` to the Subspace product. -/
theorem S_unit_prod (t v : ℕ) :
    |((3 ^ t * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ t * 2 ^ v : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ t * 2 ^ v : ℤ) : ℚ) : ℝ) = 1 := by
  have h22 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    simpa using padicNorm.padicNorm_p_of_prime (p := 2)
  have h33 : padicNorm 3 (3 : ℚ) = 3⁻¹ := by
    simpa using padicNorm.padicNorm_p_of_prime (p := 3)
  have h23 : padicNorm 2 (3 : ℚ) = 1 := by
    simpa using padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by norm_num)
  have h32 : padicNorm 3 (2 : ℚ) = 1 := by
    simpa using padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by norm_num)
  have e2 : padicNorm 2 ((3 ^ t * 2 ^ v : ℤ) : ℚ) = 2⁻¹ ^ v := by
    push_cast
    rw [padicNorm.mul, padicNorm_pow, padicNorm_pow, h22, h23, one_pow, one_mul]
  have e3 : padicNorm 3 ((3 ^ t * 2 ^ v : ℤ) : ℚ) = 3⁻¹ ^ t := by
    push_cast
    rw [padicNorm.mul, padicNorm_pow, padicNorm_pow, h33, h32, one_pow, mul_one]
  rw [e2, e3]
  push_cast
  rw [abs_of_pos (by positivity)]
  have e : (3 : ℝ) ^ t * (3⁻¹) ^ t = 1 := by rw [← mul_pow]; norm_num
  have f : (2 : ℝ) ^ v * (2⁻¹) ^ v = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 : ℝ) ^ v * (2⁻¹) ^ v * e + f

/-- **The sharp step.**  A stammer `(u, v, ℓ)` at the sharp threshold gives `v < ℓ`, the
approximation `‖x (Y₁ - Y₂) - Y₃‖ ≤ 2^{-(u + ℓ)}` with `Y₁ = 3^{t_U} 2ᵛ`, `Y₂ = 3^{t_U + t_V}`,
and the Subspace product bound. -/
theorem sharp_step (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (ε : ℝ) (hε : 0 < ε) (u v ℓ : ℕ) (hv : 0 < v)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k)
    (hineq : ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ)) :
    ∃ Y₃ : ℤ, v < ℓ ∧
      ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ ones b 0 (u + v) : ℤ) : ℤ_[2])
          - (Y₃ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
      (|((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℚ) : ℝ) *
          (padicNorm 3 ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℚ) : ℝ)) *
        (|((3 ^ ones b 0 (u + v) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ ones b 0 (u + v) : ℤ) : ℚ) : ℝ) *
          (padicNorm 3 ((3 ^ ones b 0 (u + v) : ℤ) : ℚ) : ℝ)) *
        (|(Y₃ : ℝ)| * (padicNorm 3 (Y₃ : ℚ) : ℝ) *
          ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
            o 0 * ((3 ^ ones b 0 (u + v) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖)
        ≤ (max (max |((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℝ)| |((3 ^ ones b 0 (u + v) : ℤ) : ℝ)|)
            |(Y₃ : ℝ)|) ^ (-ε) := by
  set tU := ones b 0 u with htU
  set tV := ones b u (u + v) with htV
  have hsplit : ones b 0 (u + v) = tU + tV := (ones_add b (Nat.zero_le u) (by omega)).symm
  rw [hsplit] at hineq ⊢
  set M : ℝ := 2 * 2 ^ (u + v) * 3 ^ (tU + tV) with hMdef
  have h2v : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have h3V : (1 : ℝ) ≤ 3 ^ tV := one_le_pow₀ (by norm_num)
  have h3U : (1 : ℝ) ≤ 3 ^ tU := one_le_pow₀ (by norm_num)
  have h2u : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
  have h3UV : (1 : ℝ) ≤ 3 ^ (tU + tV) := one_le_pow₀ (by norm_num)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 2 ^ (u + v) := one_le_pow₀ (by norm_num)
    rw [hMdef]; nlinarith
  have hvl : v < ℓ := by
    have h1 : M ≤ M ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one M]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h2 : (2 : ℝ) ^ (u + v + 1) ≤ 2 ^ (u + ℓ) := by
      have : (2 : ℝ) ^ (u + v + 1) ≤ M := by
        rw [hMdef, pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (u + v)]
      linarith
    have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega
  obtain ⟨cU, hcU, hU⟩ := affine_form o b horb 0 u
  obtain ⟨cV, hcV, hV⟩ := affine_form o b horb u v
  simp only [zero_add] at hU hcU
  rw [← htU] at hU hcU
  rw [← htV] at hV hcV
  set D : ℤ := 2 ^ v - 3 ^ tV with hD
  refine ⟨2 ^ u * cV - cU * D, hvl, ?_⟩
  have hdiff : ‖o u - o (u + v)‖ ≤ (2 : ℝ)⁻¹ ^ (ℓ - v) := by
    have := norm_sub_le_of_itinerary_eq (fun k => o (u + k)) (fun k => o (u + v + k))
      (fun k => b (u + k)) (fun k => b (u + v + k))
      (fun k => by simpa [add_assoc] using horb (u + k))
      (fun k => by simpa [add_assoc] using horb (u + v + k)) (ℓ - v)
      (fun k hk => by
        have := hper (u + k) (by omega) (by omega)
        rw [← this]; congr 1; omega)
    simpa using this
  have hid : o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
      ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2]) = 2 ^ u * 2 ^ v * (o u - o (u + v)) := by
    push_cast [hD]
    linear_combination (-(2 ^ v - 3 ^ tV : ℤ_[2])) * hU + 2 ^ u * hV
  have happrox : ‖o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
      ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
    rw [hid, norm_mul, norm_mul, norm_two_pow', norm_two_pow',
      show u + ℓ = u + v + (ℓ - v) by omega, pow_add, pow_add]
    gcongr
  refine ⟨happrox, ?_⟩
  have pn : ∀ (p : ℕ) (q : ℚ), (0 : ℝ) ≤ (padicNorm p q : ℝ) := fun p q => by
    exact_mod_cast padicNorm.nonneg q
  have hDR : ((D : ℤ) : ℝ) = 2 ^ v - 3 ^ tV := by rw [hD]; push_cast; ring
  have hDabs : |((D : ℤ) : ℝ)| ≤ 2 ^ v * 3 ^ tV := by
    rw [hDR, abs_le]; constructor <;> nlinarith
  have hcUR : (cU : ℝ) ≤ 2 ^ u * 3 ^ tU := by exact_mod_cast hcU.le
  have hcVR : (cV : ℝ) ≤ 2 ^ v * 3 ^ tV := by exact_mod_cast hcV.le
  have hY3R : |(((2 ^ u * cV - cU * D : ℤ)) : ℝ)| ≤ M := by
    have : (((2 ^ u * cV - cU * D : ℤ)) : ℝ) = 2 ^ u * cV - cU * ((D : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]
    have hc0 : (0 : ℝ) ≤ cU := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ cV := Nat.cast_nonneg _
    calc |2 ^ u * (cV : ℝ) - cU * ((D : ℤ) : ℝ)| ≤ |2 ^ u * (cV : ℝ)| + |cU * ((D : ℤ) : ℝ)| :=
          abs_sub _ _
      _ = 2 ^ u * cV + cU * |((D : ℤ) : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ u),
            abs_of_nonneg hc1, abs_of_nonneg hc0]
      _ ≤ 2 ^ u * (2 ^ v * 3 ^ tV) + (2 ^ u * 3 ^ tU) * (2 ^ v * 3 ^ tV) := by
          gcongr
      _ ≤ M := by
          rw [hMdef, pow_add, pow_add]
          nlinarith [mul_pos (mul_pos (by positivity : (0:ℝ) < 2 ^ u)
            (by positivity : (0:ℝ) < 2 ^ v)) (by positivity : (0:ℝ) < 3 ^ tV)]
  have hP1 := S_unit_prod tU v
  have hP2 : |((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) = 1 := by
    have := S_unit_prod (tU + tV) 0
    simpa using this
  have hY1R : |((3 ^ tU * 2 ^ v : ℤ) : ℝ)| ≤ M := by
    push_cast
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 * 2 ^ u * 3 ^ tV := by
      have := mul_le_mul h2u h3V zero_le_one (by positivity)
      linarith
    calc (3 : ℝ) ^ tU * 2 ^ v ≤ (3 ^ tU * 2 ^ v) * (2 * 2 ^ u * 3 ^ tV) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = M := by rw [hMdef]; ring
  have hY2R : |((3 ^ (tU + tV) : ℤ) : ℝ)| ≤ M := by
    push_cast
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 * 2 ^ (u + v) := by
      have : (1 : ℝ) ≤ 2 ^ (u + v) := one_le_pow₀ (by norm_num)
      linarith
    calc (3 : ℝ) ^ (tU + tV) ≤ (2 * 2 ^ (u + v)) * 3 ^ (tU + tV) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = M := by rw [hMdef]
  have hY2one : (1 : ℝ) ≤ |((3 ^ (tU + tV) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact h3UV
  have key := real_bound (ε := ε)
    (a := (|((3 ^ tU * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ)) *
      (|((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
        (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ)))
    (m1 := max |((3 ^ tU * 2 ^ v : ℤ) : ℝ)| |((3 ^ (tU + tV) : ℤ) : ℝ)|)
    (m2 := |(((2 ^ u * cV - cU * D : ℤ)) : ℝ)|)
    (e := ‖o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
      ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2])‖)
    (p3 := (padicNorm 3 (((2 ^ u * cV - cU * D : ℤ)) : ℚ) : ℝ))
    (A := 1) (B := M) (M := M) (Q := 2 ^ (u + ℓ)) hε
    (by rw [hP1, hP2]; norm_num) (by rw [hP1, hP2]; norm_num) (abs_nonneg _) hY3R (norm_nonneg _)
    (by rw [← inv_pow]; exact happrox) (pn _ _) (by exact_mod_cast padicNorm.of_int _)
    (by rw [one_mul]) (le_trans hY2one (le_trans (le_max_right _ _) (le_max_left _ _)))
    (max_le (max_le hY1R hY2R) hY3R) hineq
  calc _ = (|((3 ^ tU * 2 ^ v : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ) *
      (padicNorm 3 ((3 ^ tU * 2 ^ v : ℤ) : ℚ) : ℝ)) *
      (|((3 ^ (tU + tV) : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ) *
        (padicNorm 3 ((3 ^ (tU + tV) : ℤ) : ℚ) : ℝ)) *
      (|(((2 ^ u * cV - cU * D : ℤ)) : ℝ)| *
        ‖o 0 * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - o 0 * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) -
          ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2])‖ *
        (padicNorm 3 (((2 ^ u * cV - cU * D : ℤ)) : ℚ) : ℝ)) := by ring
    _ ≤ _ := key

/-- **Case `c ≠ 0`.**  Stammers of arbitrary length on a plane `a Y₁ + b Y₂ + c Y₃ = 0` with
`c ≠ 0` force a rational point. -/
theorem rational_of_plane_c (x : ℤ_[2]) (a b c : ℤ) (hc : c ≠ 0)
    (hst : ∀ N : ℕ, ∃ (tU tV v n : ℕ) (Y₃ : ℤ), N ≤ n ∧ 0 < v ∧ tV ≤ v ∧
      ‖x * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - x * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖
        ≤ (2 : ℝ)⁻¹ ^ n ∧ v ≤ n ∧
      a * (3 ^ tU * 2 ^ v) + b * 3 ^ (tU + tV) + c * Y₃ = 0) :
    ∃ D e : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * x = (e : ℤ_[2]) := by
  set z : ℕ → ℕ → ℤ_[2] := fun v t =>
    ((c : ℤ_[2]) * x + a) * 2 ^ v + ((b : ℤ_[2]) - c * x) * 3 ^ t with hz
  have key : ∀ (tU tV v n : ℕ) (Y₃ : ℤ),
      ‖x * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - x * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖
        ≤ (2 : ℝ)⁻¹ ^ n →
      a * (3 ^ tU * 2 ^ v) + b * 3 ^ (tU + tV) + c * Y₃ = 0 → ‖z v tV‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    intro tU tV v n Y₃ hL hpl
    have hpl' : ((a * (3 ^ tU * 2 ^ v) + b * 3 ^ (tU + tV) + c * Y₃ : ℤ) : ℤ_[2]) = 0 := by
      rw [hpl]; simp
    have hid : (c : ℤ_[2]) * (x * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) -
        x * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])) = 3 ^ tU * z v tV := by
      push_cast at hpl' ⊢
      simp only [hz]
      linear_combination (-1 : ℤ_[2]) * hpl'
    have h := congrArg norm hid
    rw [norm_mul, norm_mul, norm_three_pow, one_mul] at h
    rw [← h]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hL
  by_cases hA : ∀ V : ℕ, ∃ (tU tV v n : ℕ) (Y₃ : ℤ), V ≤ v ∧ v ≤ n ∧
      ‖x * ((3 ^ tU * 2 ^ v : ℤ) : ℤ_[2]) - x * ((3 ^ (tU + tV) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖
        ≤ (2 : ℝ)⁻¹ ^ n ∧
      a * (3 ^ tU * 2 ^ v) + b * 3 ^ (tU + tV) + c * Y₃ = 0
  · -- the block length is unbounded: `b = c x`
    refine ⟨c, b, hc, ?_⟩
    have h0 : (b : ℤ_[2]) - c * x = 0 := by
      apply eq_zero_of_norm_le
      intro V
      obtain ⟨tU, tV, v, n, Y₃, hVv, hvn, hL, hpl⟩ := hA V
      have hzv := key tU tV v n Y₃ hL hpl
      have e : ((b : ℤ_[2]) - c * x) * 3 ^ tV = z v tV - ((c : ℤ_[2]) * x + a) * 2 ^ v := by
        simp only [hz]; ring
      have h := congrArg norm e
      rw [norm_mul, norm_three_pow, mul_one] at h
      rw [h]
      refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
      · exact hzv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      · rw [norm_mul, norm_two_pow']
        exact (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hVv)
    rw [sub_eq_zero] at h0
    exact h0.symm
  · -- the block length is bounded: one block `(v₀, t₀)` recurs
    push Not at hA
    obtain ⟨V, hV⟩ := hA
    have hlab : ∀ N, ∃ s ∈ Finset.range V ×ˢ Finset.range V,
        (0 < s.1 ∧ ∃ n, N ≤ n ∧ ‖z s.1 s.2‖ ≤ (2 : ℝ)⁻¹ ^ n) := by
      intro N
      obtain ⟨tU, tV, v, n, Y₃, hN, hv, htv, hL, hvn, hpl⟩ := hst N
      have hvV : v < V := by
        by_contra hge
        push Not at hge
        exact hV tU tV v n Y₃ hge hvn hL hpl
      exact ⟨(v, tV), Finset.mem_product.2 ⟨Finset.mem_range.2 hvV,
        Finset.mem_range.2 (by omega)⟩, hv, n, hN, key _ _ _ _ _ hL hpl⟩
    have hmono : ∀ (s : ℕ × ℕ) (N N' : ℕ), N' ≤ N →
        (0 < s.1 ∧ ∃ n, N ≤ n ∧ ‖z s.1 s.2‖ ≤ (2 : ℝ)⁻¹ ^ n) →
        (0 < s.1 ∧ ∃ n, N' ≤ n ∧ ‖z s.1 s.2‖ ≤ (2 : ℝ)⁻¹ ^ n) := by
      rintro s N N' hNN' ⟨h1, n, hn, h⟩
      exact ⟨h1, n, hNN'.trans hn, h⟩
    obtain ⟨s₀, -, hall⟩ := exists_forall_of_finset (Finset.range V ×ˢ Finset.range V)
      (fun s N => 0 < s.1 ∧ ∃ n, N ≤ n ∧ ‖z s.1 s.2‖ ≤ (2 : ℝ)⁻¹ ^ n) hmono hlab
    obtain ⟨v₀, t₀⟩ := s₀
    have hv₀ : 0 < v₀ := (hall 0).1
    have hz0 : z v₀ t₀ = 0 := eq_zero_of_norm_le _ (fun N => by
      obtain ⟨-, n, hn, h⟩ := hall N
      exact h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn))
    refine ⟨c * (2 ^ v₀ - 3 ^ t₀), -(a * 2 ^ v₀ + b * 3 ^ t₀), ?_, ?_⟩
    · apply mul_ne_zero hc
      intro h
      have hodd : Odd ((2 : ℤ) ^ v₀ - 3 ^ t₀) :=
        Even.sub_odd (Int.even_pow.2 ⟨even_two, hv₀.ne'⟩) (Odd.pow (by decide))
      rw [h] at hodd
      exact absurd hodd (by decide)
    · push_cast
      simp only [hz] at hz0
      linear_combination hz0

/-- **Case `c = 0`.**  On a plane `a Y₁ + b Y₂ = 0` the block `(v, t_V)` is fixed, and Ridout's
theorem applies. -/
theorem rational_of_plane_ab (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (ε : ℝ) (hε : 0 < ε)
    (v₀ t₀ : ℕ)
    (hst : ∀ N : ℕ, ∃ u ℓ : ℕ, N ≤ u + v₀ ∧ 0 < v₀ ∧
      (∀ k, u ≤ k → k + v₀ < u + ℓ → b (k + v₀) = b k) ∧ ones b u (u + v₀) = t₀ ∧
      ((2 : ℝ) * 2 ^ (u + v₀) * 3 ^ ones b 0 (u + v₀)) ^ (1 + ε) ≤ 2 ^ (u + ℓ)) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2]) := by
  have hε2 : 0 < ε / 2 := by positivity
  set K : ℝ := 2 ^ v₀ * 3 ^ t₀ with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : (1 : ℝ) < 2 ^ (ε / 2) := Real.one_lt_rpow (by norm_num) hε2
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (K ^ (1 + ε / 2)) h1
  have hswap : ((2 : ℝ) ^ (ε / 2)) ^ n₀ = ((2 : ℝ) ^ n₀) ^ (ε / 2) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε / 2)) n₀, ← Real.rpow_natCast (2 : ℝ) n₀,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm]
  have hst' : Stammers b (ε / 2) := by
    intro N
    obtain ⟨u, ℓ, hN, hv, hper, ht, hineq⟩ := hst (max N n₀)
    refine ⟨u, v₀, ℓ, le_trans (le_max_left _ _) hN, hv, hper, ?_⟩
    set A : ℝ := 2 * 2 ^ (u + v₀) * 3 ^ ones b 0 (u + v₀) with hA
    have hA0 : 0 < A := by positivity
    have hAn : (2 : ℝ) ^ n₀ ≤ A := by
      have h2 : (2 : ℝ) ^ n₀ ≤ 2 ^ (u + v₀) :=
        pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) hN)
      have h3 : (1 : ℝ) ≤ 3 ^ ones b 0 (u + v₀) := one_le_pow₀ (by norm_num)
      have h4 : (0 : ℝ) < 2 ^ (u + v₀) := by positivity
      rw [hA]
      nlinarith
    have hKA : K ^ (1 + ε / 2) ≤ A ^ (ε / 2) := by
      refine hn₀.le.trans ?_
      rw [hswap]
      exact Real.rpow_le_rpow (by positivity) hAn hε2.le
    have heq : (2 : ℝ) * 2 ^ (u + 2 * v₀) * 3 ^ (ones b 0 (u + v₀) + ones b u (u + v₀)) =
        A * K := by
      rw [ht, hA, hK]
      ring
    rw [heq, Real.mul_rpow hA0.le hK0]
    calc A ^ (1 + ε / 2) * K ^ (1 + ε / 2) ≤ A ^ (1 + ε / 2) * A ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hKA (by positivity)
      _ = A ^ (1 + ε) := by
          rw [← Real.rpow_add hA0]
          congr 1
          ring
      _ ≤ 2 ^ (u + ℓ) := hineq
  exact rational_of_stammers hR o b horb halg (ε / 2) hε2 hst'

/-- **The sharp stammering criterion for `3x + 1` expansions**, from the three-variable Subspace
Theorem and Ridout's theorem (`CollatzStammer.SharpStammering`, stated there as an open node). -/
@[blueprint (title := "Sharp stammering rung for 3x+1 from the p-adic Subspace Theorem")]
theorem sharpStammering_of_subspace (hS : SubspaceTwoThree) (hR : RidoutTwoThree) :
    SharpStammering := by
  intro o b horb halg ε hε hst
  obtain ⟨W, hW0, hW⟩ := hS (o 0) halg ε hε
  -- every stammer at the sharp threshold lies on a plane of `W`
  have hmono : ∀ (w : ℤ × ℤ × ℤ) (N N' : ℕ), N' ≤ N →
      (∃ u v ℓ : ℕ, ∃ Y₃ : ℤ, N ≤ u + v ∧ 0 < v ∧
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
        ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ) ∧ v < ℓ ∧
        ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
          o 0 * ((3 ^ ones b 0 (u + v) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
        w.1 * (3 ^ ones b 0 u * 2 ^ v) + w.2.1 * 3 ^ ones b 0 (u + v) + w.2.2 * Y₃ = 0) →
      (∃ u v ℓ : ℕ, ∃ Y₃ : ℤ, N' ≤ u + v ∧ 0 < v ∧
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
        ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ) ∧ v < ℓ ∧
        ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
          o 0 * ((3 ^ ones b 0 (u + v) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
        w.1 * (3 ^ ones b 0 u * 2 ^ v) + w.2.1 * 3 ^ ones b 0 (u + v) + w.2.2 * Y₃ = 0) := by
    rintro w N N' hNN' ⟨u, v, ℓ, Y₃, hN, rest⟩
    exact ⟨u, v, ℓ, Y₃, hNN'.trans hN, rest⟩
  have hlab : ∀ N, ∃ w ∈ W, ∃ u v ℓ : ℕ, ∃ Y₃ : ℤ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
      ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ) ∧ v < ℓ ∧
      ‖o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
        o 0 * ((3 ^ ones b 0 (u + v) : ℤ) : ℤ_[2]) - (Y₃ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
      w.1 * (3 ^ ones b 0 u * 2 ^ v) + w.2.1 * 3 ^ ones b 0 (u + v) + w.2.2 * Y₃ = 0 := by
    intro N
    obtain ⟨u, v, ℓ, hN, hv, hper, hineq⟩ := hst N
    obtain ⟨Y₃, hvl, happ, hprod⟩ := sharp_step o b horb ε hε u v ℓ hv hper hineq
    have hne : ((3 ^ ones b 0 u * 2 ^ v : ℤ), (3 ^ ones b 0 (u + v) : ℤ), Y₃) ≠ 0 := by
      intro h
      have h2 := congrArg (fun y : ℤ × ℤ × ℤ => y.2.1) h
      simp at h2
    obtain ⟨w, hw, hpl⟩ := hW _ _ _ hne hprod
    exact ⟨w, hw, u, v, ℓ, Y₃, hN, hv, hper, hineq, hvl, happ, hpl⟩
  obtain ⟨⟨a, b', c⟩, hwW, hall⟩ := exists_forall_of_finset W _ hmono hlab
  by_cases hc : c = 0
  · -- `c = 0`: the block `(v, t_V)` is fixed by `a 2ᵛ = -b' 3^{t_V}`
    subst hc
    have hred : ∀ u v : ℕ, a * (3 ^ ones b 0 u * 2 ^ v) + b' * 3 ^ ones b 0 (u + v) = 0 →
        a * 2 ^ v = -(b' * 3 ^ ones b u (u + v)) := by
      intro u v hpl
      have hsplit : ones b 0 (u + v) = ones b 0 u + ones b u (u + v) :=
        (ones_add b (Nat.zero_le u) (Nat.le_add_right u v)).symm
      rw [hsplit, pow_add] at hpl
      have h3 : (3 : ℤ) ^ ones b 0 u ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ h3
      linear_combination hpl
    have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      apply hW0
      obtain ⟨u, v, ℓ, Y₃, -, -, -, -, -, -, hpl⟩ := hall 0
      have := hred u v (by simpa using hpl)
      have hb : b' = 0 := by
        have h3 : (3 : ℤ) ^ ones b u (u + v) ≠ 0 := pow_ne_zero _ (by norm_num)
        have : b' * 3 ^ ones b u (u + v) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right h3
      rw [hb] at hwW
      exact hwW
    obtain ⟨u₀, v₀, ℓ₀, Y₀, -, hv₀, -, -, -, -, hpl₀⟩ := hall 0
    have e₀ := hred u₀ v₀ (by simpa using hpl₀)
    apply rational_of_plane_ab hR o b horb halg ε hε v₀ (ones b u₀ (u₀ + v₀))
    intro N
    obtain ⟨u, v, ℓ, Y₃, hN, hv, hper, hineq, -, -, hpl⟩ := hall N
    have e := hred u v (by simpa using hpl)
    have hcross : (2 : ℤ) ^ v * 3 ^ ones b u₀ (u₀ + v₀) = 2 ^ v₀ * 3 ^ ones b u (u + v) := by
      apply mul_left_cancel₀ ha
      linear_combination (3 : ℤ) ^ ones b u₀ (u₀ + v₀) * e - (3 : ℤ) ^ ones b u (u + v) * e₀
    have hcrossN : 2 ^ v * 3 ^ ones b u₀ (u₀ + v₀) = 2 ^ v₀ * 3 ^ ones b u (u + v) := by
      exact_mod_cast hcross
    obtain ⟨hvv, htt⟩ := pow_two_three_inj hcrossN
    subst hvv
    exact ⟨u, ℓ, hN, hv, hper, htt, hineq⟩
  · -- `c ≠ 0`
    apply rational_of_plane_c (o 0) a b' c hc
    intro N
    obtain ⟨u, v, ℓ, Y₃, hN, hv, hper, hineq, hvl, happ, hpl⟩ := hall N
    have hsplit : ones b 0 (u + v) = ones b 0 u + ones b u (u + v) :=
      (ones_add b (Nat.zero_le u) (Nat.le_add_right u v)).symm
    have htv : ones b u (u + v) ≤ v := by
      unfold ones
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    rw [hsplit] at happ hpl
    exact ⟨ones b 0 u, ones b u (u + v), v, u + ℓ, Y₃, by omega, hv, htv, happ, by omega, hpl⟩

end NormalNumbers.ConjugateDrift.CollatzSubspace
