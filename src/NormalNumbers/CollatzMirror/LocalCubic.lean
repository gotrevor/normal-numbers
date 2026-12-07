/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CritPrefix

/-!
# Root counts at a critical point with a cubic term of the same valuation (lane G, lap 33)

The deep Newton stratum of the degenerate gaps contains pairs whose disk polynomial has
`v_3(c_2) = 6` and `3^6 ∣ c_1`; there the cubic Taylor coefficient has valuation `≥ 6` (`= 6` when
`v_3(e) = 1`), the same as the quadratic one, so the local form at a critical point `s₀` is

    F(s) = V + λ x + 3^α u x² + 3^α w x³ + 3^{α+1} x⁴ H(s),   x = s − s₀,   3 ∤ u,

(`LocalCub`), not the `LocalQuad` form of the quadratic stratum.  The roots split by `x mod 3`:

* **near roots** (`3 ∣ x`): substituting `s = c + 3y` (`c ≡ s₀ mod 3`) gives a polynomial in `y` in
  `LocalQuad` form with `α + 2` (`localQuad_comp_of_localCub`), and the near roots among
  `s < 3^{M+1}` correspond to its roots among `y < 3^M` (`card_filter_class_eq`);
* **far roots** (`3 ∤ x`): in each class mod 3 the derivative has valuation exactly `α`
  (`dvd_sub_of_far_roots`), so each class holds at most `3^{M+1−(L−α)}` roots mod `3^L`
  (`card_far_class_le`).

`card_roots_le_localCub`: roots `≤ 2·3^{M+1−(L−α)} + (near count)`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

section Cubic

variable {F H : ℤ[X]} {V lam u w s₀ : ℤ} {α : ℕ}

/-- The local form of `F` at `s₀` with a cubic term of the same valuation as the quadratic one. -/
def LocalCub (F : ℤ[X]) (V lam u w s₀ : ℤ) (α : ℕ) (H : ℤ[X]) : Prop :=
  ∀ s : ℤ, F.eval s = V + lam * (s - s₀) + 3 ^ α * u * (s - s₀) ^ 2 + 3 ^ α * w * (s - s₀) ^ 3 +
    3 ^ (α + 1) * ((s - s₀) ^ 4 * H.eval s)

/-- **The local cubic form from the Taylor expansion at `s₀`.** -/
theorem localCub_of_taylor (F : ℤ[X]) (s₀ : ℤ) {α : ℕ} {u w : ℤ}
    (h2 : (hasseDeriv 2 F).eval s₀ = 3 ^ α * u) (h3 : (hasseDeriv 3 F).eval s₀ = 3 ^ α * w)
    (hk : ∀ k, 4 ≤ k → (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv k F).eval s₀) :
    ∃ H : ℤ[X], LocalCub F (F.eval s₀) (F.derivative.eval s₀) u w s₀ α H := by
  set T := taylor s₀ F with hT
  set R := T - (C (F.eval s₀) + C (F.derivative.eval s₀) * X + C (3 ^ α * u) * X ^ 2 +
    C (3 ^ α * w) * X ^ 3) with hRdef
  have hR0 : ∀ d, d < 4 → R.coeff d = 0 := by
    intro d hd
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    interval_cases d
    · simp [hT, taylor_coeff_zero]
    · simp [hT, taylor_coeff_one]
    · simp [hT, taylor_coeff, h2]
    · simp [hT, taylor_coeff, h3]
  have hR4 : ∀ d, 4 ≤ d → R.coeff d = T.coeff d := by
    intro d hd
    have h1 : d ≠ 0 := by omega
    have h2' : d ≠ 1 := by omega
    have h3' : d ≠ 2 := by omega
    have h4 : d ≠ 3 := by omega
    simp only [hRdef, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [if_neg h1, if_neg (Ne.symm h2'), if_neg h3', if_neg h4]; ring
  have hX : X ^ 4 ∣ R := X_pow_dvd_iff.2 fun d hd => hR0 d hd
  obtain ⟨R', hR'⟩ := hX
  have hC : C ((3 : ℤ) ^ (α + 1)) ∣ R' := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have : R'.coeff i = R.coeff (i + 4) := by rw [hR', coeff_X_pow_mul]
    rw [this, hR4 _ (by omega), hT, taylor_coeff]; exact hk _ (by omega)
  obtain ⟨G', hG'⟩ := hC
  refine ⟨G'.comp (X - C s₀), fun s => ?_⟩
  have hev : F.eval s = T.eval (s - s₀) := by rw [hT, taylor_eval, sub_add_cancel]
  have hTe : T = C (F.eval s₀) + C (F.derivative.eval s₀) * X + C (3 ^ α * u) * X ^ 2 +
      C (3 ^ α * w) * X ^ 3 + X ^ 4 * (C (3 ^ (α + 1)) * G') := by
    rw [← hG', ← hR', hRdef]; ring
  rw [hev, hTe]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_comp]
  ring

/-- **Near roots: substitution `s = c + 3y`.**  The substituted polynomial is in local quadratic
form with `α + 2` at `y₀`. -/
theorem localQuad_comp_of_localCub (hF : LocalCub F V lam u w s₀ α H) (c y₀ : ℤ)
    (hs : s₀ = c + 3 * y₀) :
    LocalQuad (F.comp (C c + C 3 * X)) V (3 * lam) u y₀ (α + 2)
      (C w + C 9 * ((X - C y₀) * H.comp (C c + C 3 * X))) := by
  intro y
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_sub]
  rw [hF, hs]
  ring

/-- **Far roots are simple.**  Two roots mod `3^L` with `3 ∤ x₁` and `x₁ ≡ x₂ mod 3` are congruent
mod `3^{L−α}`: the difference quotient is `3^α` times `2u x₁ + 3(⋯)`. -/
theorem dvd_sub_of_far_roots (hF : LocalCub F V lam u w s₀ α H) (hu : ¬ (3 : ℤ) ∣ u) {L : ℕ}
    (hαL : α + 1 ≤ L) (hl : (3 : ℤ) ^ L ∣ lam) {s₁ s₂ : ℤ} (h1 : (3 : ℤ) ^ L ∣ F.eval s₁)
    (h2 : (3 : ℤ) ^ L ∣ F.eval s₂) (hx : ¬ (3 : ℤ) ∣ s₁ - s₀) (h12 : (3 : ℤ) ∣ s₁ - s₂) :
    (3 : ℤ) ^ (L - α) ∣ s₁ - s₂ := by
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub s₁ s₂ H
  obtain ⟨l', hl'⟩ : (3 : ℤ) ^ (α + 1) ∣ lam := dvd_trans (pow_dvd_pow 3 hαL) hl
  obtain ⟨t, ht⟩ := h12
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, s₁ = s₀ + x₁ := ⟨s₁ - s₀, by ring⟩
  subst hx₁
  have hs₂ : s₂ = s₀ + x₁ - 3 * t := by linear_combination -ht
  subst hs₂
  have hx' : ¬ (3 : ℤ) ∣ x₁ := by simpa using hx
  set W : ℤ := 3 * l' + u * (2 * x₁ - 3 * t) + w * (3 * x₁ ^ 2 - 9 * x₁ * t + 9 * t ^ 2) +
    3 * ((x₁ ^ 3 + x₁ ^ 2 * (x₁ - 3 * t) + x₁ * (x₁ - 3 * t) ^ 2 + (x₁ - 3 * t) ^ 3) *
      H.eval (s₀ + x₁) + (x₁ - 3 * t) ^ 4 * q) with hW
  have hW3 : ¬ (3 : ℤ) ∣ W := by
    intro hd
    have e1 : 2 * u * x₁ = W - 3 * (l' - u * t + w * (x₁ ^ 2 - 3 * x₁ * t + 3 * t ^ 2) +
        ((x₁ ^ 3 + x₁ ^ 2 * (x₁ - 3 * t) + x₁ * (x₁ - 3 * t) ^ 2 + (x₁ - 3 * t) ^ 3) *
          H.eval (s₀ + x₁) + (x₁ - 3 * t) ^ 4 * q)) := by
      rw [hW]; ring
    have : (3 : ℤ) ∣ 2 * u * x₁ := by
      rw [e1]; exact dvd_sub hd (dvd_mul_right _ _)
    rcases (Int.prime_three.dvd_mul).1 this with h | h
    · rcases (Int.prime_three.dvd_mul).1 h with h | h
      · norm_num at h
      · exact hu h
    · exact hx' h
  have hdiff : F.eval (s₀ + x₁) - F.eval (s₀ + x₁ - 3 * t) =
      3 ^ α * ((s₀ + x₁ - (s₀ + x₁ - 3 * t)) * W) := by
    have hH2 : H.eval (s₀ + x₁ - 3 * t) = H.eval (s₀ + x₁) - (s₀ + x₁ - (s₀ + x₁ - 3 * t)) * q := by
      linear_combination -hq
    rw [hF (s₀ + x₁), hF (s₀ + x₁ - 3 * t), hH2, hW, hl']
    ring
  have hL : (3 : ℤ) ^ L = 3 ^ α * 3 ^ (L - α) := by
    rw [← pow_add]; congr 1; omega
  have hD : (3 : ℤ) ^ α * 3 ^ (L - α) ∣ 3 ^ α * ((s₀ + x₁ - (s₀ + x₁ - 3 * t)) * W) := by
    rw [← hL, ← hdiff]; exact dvd_sub h1 h2
  have hD2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ α ≠ 0)).1 hD
  have hcop : IsCoprime ((3 : ℤ) ^ (L - α)) W :=
    ((Int.prime_three.coprime_iff_not_dvd).2 hW3).pow_left
  exact hcop.dvd_of_dvd_mul_right hD2

/-- **Far class count.**  The roots mod `3^L` in a residue class mod 3 not containing `s₀` are
congruent mod `3^{L−α}`: at most `3^{M−(L−α)}` of them below `3^M`. -/
theorem card_far_class_le (hF : LocalCub F V lam u w s₀ α H) (hu : ¬ (3 : ℤ) ∣ u) {L : ℕ}
    (hαL : α + 1 ≤ L) (hl : (3 : ℤ) ^ L ∣ lam) (c M : ℕ) (hc : ¬ (3 : ℤ) ∣ (c : ℤ) - s₀) :
    ((range (3 ^ M)).filter (fun s : ℕ => s % 3 = c ∧ (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤
      3 ^ (M - (L - α)) := by
  refine card_le_of_modEq_pow (fun s hs => (mem_filter.1 hs).1) ?_
  intro s hs s' hs'
  obtain ⟨-, hsc, hsr⟩ := mem_filter.1 hs
  obtain ⟨-, hsc', hsr'⟩ := mem_filter.1 hs'
  have hx : ¬ (3 : ℤ) ∣ (s : ℤ) - s₀ := by
    intro hd; apply hc
    have : (3 : ℤ) ∣ (s : ℤ) - c := ⟨((s / 3 : ℕ) : ℤ), by omega⟩
    have := dvd_sub hd this
    rwa [show (s : ℤ) - s₀ - ((s : ℤ) - c) = (c : ℤ) - s₀ by ring] at this
  have h12 : (3 : ℤ) ∣ (s : ℤ) - s' := ⟨((s / 3 : ℕ) : ℤ) - ((s' / 3 : ℕ) : ℤ), by omega⟩
  have hd := dvd_sub_of_far_roots hF hu hαL hl hsr hsr' hx h12
  have : s ≡ s' [MOD 3 ^ (L - α)] := by
    rw [Nat.modEq_iff_dvd]; push_cast; rw [← neg_sub]; exact dvd_neg.2 hd
  exact this

end Cubic

/-- **The near class as a polynomial in `y`.**  Roots `s < 3^{M+1}` with `s ≡ c mod 3` correspond
to roots `y < 3^M` of `F(c + 3y)`. -/
theorem card_filter_class_eq (F : ℤ[X]) (L c M : ℕ) (hc : c < 3) :
    ((range (3 ^ (M + 1))).filter (fun s : ℕ => s % 3 = c ∧ (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card =
      ((range (3 ^ M)).filter (fun y : ℕ =>
        (3 : ℤ) ^ L ∣ (F.comp (C (c : ℤ) + C 3 * X)).eval (y : ℤ))).card := by
  have himg : (range (3 ^ (M + 1))).filter
      (fun s : ℕ => s % 3 = c ∧ (3 : ℤ) ^ L ∣ F.eval (s : ℤ)) =
      ((range (3 ^ M)).filter (fun y : ℕ =>
        (3 : ℤ) ^ L ∣ (F.comp (C (c : ℤ) + C 3 * X)).eval (y : ℤ))).image
          (fun y => c + 3 * y) := by
    ext s
    simp only [mem_filter, mem_range, mem_image, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    constructor
    · rintro ⟨hs, hsc, hP⟩
      refine ⟨s / 3, ⟨?_, ?_⟩, ?_⟩
      · rw [pow_succ] at hs; omega
      · have : ((c : ℤ) + 3 * ((s / 3 : ℕ) : ℤ)) = (s : ℤ) := by omega
        rw [this]; exact hP
      · omega
    · rintro ⟨y, ⟨hy, hP⟩, rfl⟩
      refine ⟨by rw [pow_succ]; omega, by omega, ?_⟩
      push_cast; exact hP
  rw [himg, card_image_of_injective _ (fun a b h => by omega)]

/-- The roots below `3^M` split into the three residue classes mod 3. -/
theorem card_filter_le_three_classes (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    ((range (3 ^ M)).filter P).card ≤
      ((range (3 ^ M)).filter (fun s => s % 3 = 0 ∧ P s)).card +
      ((range (3 ^ M)).filter (fun s => s % 3 = 1 ∧ P s)).card +
      ((range (3 ^ M)).filter (fun s => s % 3 = 2 ∧ P s)).card := by
  have h : (range (3 ^ M)).filter P =
      ((range (3 ^ M)).filter (fun s => s % 3 = 0 ∧ P s)) ∪
      ((range (3 ^ M)).filter (fun s => s % 3 = 1 ∧ P s)) ∪
      ((range (3 ^ M)).filter (fun s => s % 3 = 2 ∧ P s)) := by
    ext s; simp only [mem_filter, mem_union]
    have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    tauto
  rw [h]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

section Cubic

variable {F H : ℤ[X]} {V lam u w s₀ : ℤ} {α : ℕ}

/-- **Root count in local cubic form.**  With `c = s₀ mod 3`, the roots mod `3^L` below `3^{M+1}`
number at most `2·3^{M+1−(L−α)}` (far) plus the roots below `3^M` of `F(c + 3y)` (near), and the
latter polynomial is in local quadratic form with `α + 2` at `y₀ = ⌊s₀/3⌋`. -/
@[blueprint (title := "Root count at a critical point with a cubic term of equal valuation: at most 2·3^(M+1-(L-alpha)) far roots plus the near roots, which form a local quadratic of valuation alpha+2")]
theorem card_roots_le_localCub (hF : LocalCub F V lam u w s₀ α H) (hu : ¬ (3 : ℤ) ∣ u) {L : ℕ}
    (hαL : α + 1 ≤ L) (hl : (3 : ℤ) ^ L ∣ lam) (M : ℕ) :
    ∃ c : ℕ, c < 3 ∧ LocalQuad (F.comp (C (c : ℤ) + C 3 * X)) V (3 * lam) u (s₀ / 3) (α + 2)
        (C w + C 9 * ((X - C (s₀ / 3)) * H.comp (C (c : ℤ) + C 3 * X))) ∧
      ((range (3 ^ (M + 1))).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤
        2 * 3 ^ (M + 1 - (L - α)) + ((range (3 ^ M)).filter (fun y : ℕ =>
          (3 : ℤ) ^ L ∣ (F.comp (C (c : ℤ) + C 3 * X)).eval (y : ℤ))).card := by
  have h3 : (0 : ℤ) ≤ s₀ % 3 := Int.emod_nonneg _ (by norm_num)
  obtain ⟨c, hcz, hc3⟩ : ∃ c : ℕ, (c : ℤ) = s₀ % 3 ∧ c < 3 :=
    ⟨(s₀ % 3).toNat, Int.toNat_of_nonneg h3, by omega⟩
  refine ⟨c, hc3, localQuad_comp_of_localCub hF _ _ (by omega), ?_⟩
  have hclass : ∀ ρ : ℕ, ρ < 3 →
      ((range (3 ^ (M + 1))).filter (fun s : ℕ => s % 3 = ρ ∧ (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤
        if ρ = c then ((range (3 ^ M)).filter (fun y : ℕ =>
          (3 : ℤ) ^ L ∣ (F.comp (C (c : ℤ) + C 3 * X)).eval (y : ℤ))).card
        else 3 ^ (M + 1 - (L - α)) := by
    intro ρ hρ
    split_ifs with h
    · subst h; exact (card_filter_class_eq F L _ M hρ).le
    · refine card_far_class_le hF hu hαL hl ρ (M + 1) ?_
      intro ⟨t, ht⟩; apply h; omega
  have hsplit := card_filter_le_three_classes (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ)) (M + 1)
  have h0 := hclass 0 (by norm_num)
  have h1 := hclass 1 (by norm_num)
  have h2 := hclass 2 (by norm_num)
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  · rw [if_pos rfl] at h0; rw [if_neg (by norm_num)] at h1 h2; omega
  · rw [if_pos rfl] at h1; rw [if_neg (by norm_num)] at h0 h2; omega
  · rw [if_pos rfl] at h2; rw [if_neg (by norm_num)] at h0 h1; omega

end Cubic

end NormalNumbers.CollatzMirror.Sibling
