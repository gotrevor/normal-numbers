/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistSubspaceSource
import NormalNumbers.SqrtTwoRoutes.PairWindow
import NormalNumbers.SqrtTwoRoutes.RidoutEscape
import Architect

/-!
# Roth and Ridout from the transcribed Subspace Theorem: a general set of primes

`TwistSubspaceSource.SubspaceTheoremQ` is the one transcription of the Subspace Theorem the repo
trusts (Waldschmidt, *Words and transcendence*, 2009, Theorem 4.4).  Its three derivations in
`TwistSubspaceSource` all use the places `{∞, 2, 3}` and put the algebraic coefficient at a finite
place or nowhere.  This file exercises the two clauses they leave untouched, the arbitrary finite
set of primes and an algebraic coefficient at the infinite place, on the two consequences the
source itself draws on the same page, and derives the repo's two remaining Ridout-type cited Props.

## The source

Same text and PDF as `TwistSubspaceSource` (Section 4.1, read with `pdftotext`, 2026-12-06).
Verbatim:

> **Theorem 4.2 (Thue, Siegel, Roth, 1955).**  For any real algebraic number `α` and any `ε > 0`,
> the set of `p/q ∈ ℚ` with `|α − p/q| < q^{−2−ε}` is finite.
>
> **Theorem 4.3 (Ridout, 1957).**  For any `g ⩾ 2`, any real algebraic number `α` and any `ε > 0`,
> the set of `p/q ∈ ℚ` with `q = g^k` and `|α − p/q| < q^{−1−ε}` is finite.
>
> Theorem 4.2 due to Thue-Siegel-Roth follows from Theorem 4.4 if one takes `S = {∞}`, `m = 2`,
> `L_0(x_0, x_1) = x_0`, `L_1(x_0, x_1) = αx_0 − x_1`.  Theorem 4.3 due to Ridout is also a
> consequence of Theorem 4.4 if one takes `S = {∞} ∪ {ℓ : ℓ prime and ℓ | g}` and
> `L_{0,∞}(x_0, x_1) = x_0`, `L_{1,∞}(x_0, x_1) = αx_0 − x_1`, `L_{0,ℓ}(x_0, x_1) = x_0`,
> `L_{1,ℓ}(x_0, x_1) = x_1`.

## Contents

* `prod_padicNorm_primeFactors`: the product formula on the primes of `n`,
  `∏_{ℓ ∣ n} |n|_ℓ = 1/n`.  (The source assumes `g` squarefree to get it; that is not needed.)
* `ridout_cofactor_finite`: **one statement containing both theorems.**  For `g ≥ 1`, a real
  algebraic `α`, `ν ≥ 0` and `κ > 1 + ν`, only finitely many rationals `p/q` with `q = h g^k`,
  `h ≤ q^ν`, satisfy `|α − p/q| < q^(−κ)`.  Given `SubspaceTheoremQ`, with the forms of the source.
  No irrationality is assumed (the theorems of the source do not assume it either).
* `roth_of_subspace` (Theorem 4.2: `g = 1`, `ν = 1`) and `ridout_of_subspace` (Theorem 4.3:
  `h = 1`, `ν = 0`), in the wording of the source.
* `ridoutCofactorTwo_of_subspace`, `ridoutDyadic_of_subspace`: the two Ridout-type hypothesis
  Props of the `√2` lane (`SqrtTwoRoutes.RidoutEscape.RidoutCofactorTwo`,
  `SqrtTwoRoutes.PairWindow.RidoutDyadic`) are theorems given `SubspaceTheoremQ`.  With
  `TwistSubspaceSource` that makes five: every qualitative Subspace- or Ridout-type Prop cited in
  the repo follows from the one transcription.  `ridoutDyadic_of_cofactorTwo` is the edge between
  the two (`RidoutDyadic` is the case `h = 1`, `ν = 0`).

What this does *not* check: the Subspace Theorem itself (see `TwistSubspaceSource`), and the
quantitative Props of the `√2` lane (`BugeaudEvertseLines`, `BugeaudEvertseChanges`,
`BugeaudEvertseCofactor`), which bound the *number* of exceptions and do not follow from a
qualitative statement.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistRidout

open TwistSubspaceSource

attribute [local instance] TwistSubspaceSource.factPrime

/-! ### The product formula on the primes of `n` -/

/-- **The product formula on the primes of `n`**: `∏_{ℓ ∣ n} |n|_ℓ = 1/n`. -/
theorem prod_padicNorm_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, padicNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  have h1 : ∀ p ∈ n.primeFactors,
      padicNorm p (n : ℚ) = ((p : ℚ) ^ (n.factorization p))⁻¹ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn), _root_.padicValRat.of_nat,
      ← Nat.factorization_def n hpp, zpow_neg, zpow_natCast]
  rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib]
  congr 1
  have h2 := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h2
  exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) h2

/-- The primes dividing `g`, as places of `ℚ`. -/
def primesOf (g : ℕ) : Finset Nat.Primes :=
  (Finset.subtype Nat.Prime g.primeFactors : Finset {p : ℕ // p.Prime})

theorem prod_primesOf (g : ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ primesOf g, f (p : ℕ) = ∏ p ∈ g.primeFactors, f p := by
  have h : ∏ x ∈ Finset.subtype Nat.Prime g.primeFactors, f (x : ℕ) =
      ∏ x ∈ g.primeFactors.filter Nat.Prime, f x :=
    Finset.prod_subtype_eq_prod_filter f
  have hf : g.primeFactors.filter Nat.Prime = g.primeFactors :=
    Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hf] at h
  unfold primesOf
  exact h

/-- The finite places of Ridout's argument: at the primes of `g` the forms `x₀, x₁` evaluated at
`(h g^k, x₁)` have product at most `g^(-k)`. -/
theorem finitePlaces_le {g : ℕ} (hg : g ≠ 0) (h k : ℕ) (x₁ : ℤ) :
    ∏ p ∈ primesOf g, ∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p : ℕ)]) i l *
        (((![((h * g ^ k : ℕ) : ℤ), x₁] : Fin 2 → ℤ) l : ℤ) : ℚ_[(p : ℕ)])‖ ≤ ((g : ℝ) ^ k)⁻¹ := by
  have hterm : ∀ p : Nat.Primes,
      (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p : ℕ)]) i l *
        (((![((h * g ^ k : ℕ) : ℤ), x₁] : Fin 2 → ℤ) l : ℤ) : ℚ_[(p : ℕ)])‖) ≤
        ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k := by
    intro p
    have e : (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p : ℕ)]) i l *
        (((![((h * g ^ k : ℕ) : ℤ), x₁] : Fin 2 → ℤ) l : ℤ) : ℚ_[(p : ℕ)])‖) =
        ‖(h : ℚ_[(p : ℕ)])‖ * ‖(g : ℚ_[(p : ℕ)])‖ ^ k * ‖(x₁ : ℚ_[(p : ℕ)])‖ := by
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, zero_add]
      rw [show (((h * g ^ k : ℕ) : ℤ) : ℚ_[(p : ℕ)]) = (h : ℚ_[(p : ℕ)]) * (g : ℚ_[(p : ℕ)]) ^ k by
        norm_cast, norm_mul, norm_pow]
    rw [e]
    have h1 : ‖(h : ℚ_[(p : ℕ)])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := (p : ℕ)) (h : ℤ)
      rwa [Int.cast_natCast] at this
    have h2 : ‖(x₁ : ℚ_[(p : ℕ)])‖ ≤ 1 := Padic.norm_int_le_one _
    have h3 : ‖(g : ℚ_[(p : ℕ)])‖ = ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) := by
      rw [← Padic.eq_padicNorm, Rat.cast_natCast]
    rw [h3]
    have h4 : (0 : ℝ) ≤ ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k :=
      pow_nonneg (by exact_mod_cast padicNorm.nonneg _) k
    calc ‖(h : ℚ_[(p : ℕ)])‖ * ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k * ‖(x₁ : ℚ_[(p : ℕ)])‖
        ≤ 1 * ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 h4) h2 (norm_nonneg _)
            (by rw [one_mul]; exact h4)
      _ = ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k := by ring
  calc ∏ p ∈ primesOf g, ∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p : ℕ)]) i l *
        (((![((h * g ^ k : ℕ) : ℤ), x₁] : Fin 2 → ℤ) l : ℤ) : ℚ_[(p : ℕ)])‖
      ≤ ∏ p ∈ primesOf g, ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k :=
        Finset.prod_le_prod₀ (fun p _ => Finset.prod_nonneg fun i _ => norm_nonneg _)
          (fun p _ => hterm p)
    _ = ((g : ℝ) ^ k)⁻¹ := by
        rw [show (∏ p ∈ primesOf g, ((padicNorm (p : ℕ) (g : ℚ) : ℚ) : ℝ) ^ k) =
            ∏ p ∈ g.primeFactors, ((padicNorm p (g : ℚ) : ℚ) : ℝ) ^ k from
          prod_primesOf g (fun n => ((padicNorm n (g : ℚ) : ℚ) : ℝ) ^ k), Finset.prod_pow,
          ← Rat.cast_prod, prod_padicNorm_primeFactors hg, Rat.cast_inv, Rat.cast_natCast,
          inv_pow]

/-! ### Ridout's theorem with a cofactor -/

/-- **Roth and Ridout in one statement, from the transcribed Subspace Theorem.**  Let `g ≥ 1`,
`α` a real algebraic number, `ν ≥ 0` and `κ > 1 + ν`.  The rationals `p/q` whose denominator is
`q = h g^k` with cofactor `h ≤ q^ν`, and with `|α − p/q| < q^(−κ)`, form a finite set.

The forms are the source's: `x₀, αx₀ − x₁` at `∞` and `x₀, x₁` at each prime of `g`.  At
`x = (q, p)` the product is at most `q · |qα − p| · g^(−k) = h |qα − p| < q^(1 + ν − κ)`, and
`‖x‖ ≤ (|α| + 1) q`, so the points with `q ≥ |α| + 1` lie on finitely many lines through the
origin, each of which carries one ratio `p/q`.  The points with `q < |α| + 1` are finitely many. -/
@[blueprint (title := "Roth and Ridout (with a cofactor) from the transcribed Subspace Theorem: general base")]
theorem ridout_cofactor_finite (hS : SubspaceTheoremQ) {g : ℕ} (hg : 1 ≤ g) {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ν κ : ℝ} (hν : 0 ≤ ν) (hκ : 1 + ν < κ) :
    {r : ℚ | ∃ (p : ℤ) (h k : ℕ), 0 < h ∧ (h : ℝ) ≤ ((h * g ^ k : ℕ) : ℝ) ^ ν ∧
        r = (p : ℚ) / ((h * g ^ k : ℕ) : ℚ) ∧
        |α - (p : ℝ) / ((h * g ^ k : ℕ) : ℝ)| < ((h * g ^ k : ℕ) : ℝ) ^ (-κ)}.Finite := by
  classical
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = κ - 1 - ν := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨E, hE0, hE⟩ := hS 2 (le_refl 2) (primesOf g)
    (![![1, 0], ![α, -1]] : Fin 2 → Fin 2 → ℝ)
    (fun p => (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p : ℕ)]))
    (indep_alpha' α) (alg_alpha' hα) (fun p _ => indep_id _) (fun p _ => alg_id _)
    (ε / 2) (half_pos hεpos)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |α| + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg α]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌈B⌉₊ := ⟨_, rfl⟩
  have hBQ : B ≤ Q := by rw [hQ]; exact Nat.le_ceil B
  refine (Finset.finite_toSet (E.image (fun a => -(a 0) / a 1) ∪
    ((Finset.range (Q + 1)) ×ˢ (Finset.Icc (-((Q * Q : ℕ) : ℤ)) ((Q * Q : ℕ) : ℤ))).image
      (fun z => (z.2 : ℚ) / (z.1 : ℚ)))).subset ?_
  rintro r ⟨p, h, k, hh, hcof, rfl, hlt⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = h * g ^ k := ⟨_, rfl⟩
  rw [← hq] at hcof hlt ⊢
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hgk : (0 : ℝ) < (g : ℝ) ^ k := pow_pos hgR k
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Nat.mul_pos hh (pow_pos (by omega) k)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqκ : (q : ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hqR (by linarith)
  have hpabs : |(p : ℝ)| ≤ B * q := by
    have h1 : |(p : ℝ) / q| - |α| ≤ |(p : ℝ) / q - α| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    have h2 : |(p : ℝ) / q| ≤ B := by rw [hB]; linarith
    rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at h2
    exact h2
  rw [Finset.mem_coe, Finset.mem_union]
  by_cases hsmall : (q : ℝ) < B
  · -- small denominators: a finite box
    right
    have hqQ : q < Q := by exact_mod_cast lt_of_lt_of_le hsmall hBQ
    have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ.le
    have hpQ : |(p : ℝ)| ≤ ((Q * Q : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact hpabs.trans (mul_le_mul hBQ hqQR hqpos.le (by positivity))
    obtain ⟨hlo, hhi⟩ := abs_le.mp hpQ
    refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hqQ), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, rfl⟩
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  · -- large denominators: the Subspace Theorem
    left
    have hBq : B ≤ q := not_lt.mp hsmall
    have hq0' : q ≠ 0 := by omega
    have hxy : (q : ℤ) ≠ 0 ∨ p ≠ 0 := Or.inl (by exact_mod_cast hq0')
    have hinf : (∏ i, |∑ l, (![![1, 0], ![α, -1]] : Fin 2 → Fin 2 → ℝ) i l *
        (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℝ)|) = (q : ℝ) * |α * q - p| := by
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg, Int.cast_natCast]
      rw [abs_of_pos hqpos]
    have hfin := finitePlaces_le (g := g) (by omega) h k p
    rw [← hq] at hfin
    have hbound : (q : ℝ) * |α * q - p| * ((g : ℝ) ^ k)⁻¹ ≤ (q : ℝ) ^ (-ε) := by
      have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
      have e1 : α * q - p = q * (α - p / q) := by
        have : (p : ℝ) / q * q = p := div_mul_cancel₀ _ hq0
        linear_combination this
      have hqcast : (q : ℝ) = h * (g : ℝ) ^ k := by rw [hq, Nat.cast_mul, Nat.cast_pow]
      have e2 : (q : ℝ) * ((g : ℝ) ^ k)⁻¹ = h := by
        rw [hqcast, mul_assoc, mul_inv_cancel₀ hgk.ne', mul_one]
      have e3 : (q : ℝ) ^ (-ε) = (q : ℝ) ^ ν * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-κ)) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1
        rw [hε]; ring
      rw [e1, abs_mul, abs_of_pos hqpos, e3, Real.rpow_one]
      calc (q : ℝ) * ((q : ℝ) * |α - p / q|) * ((g : ℝ) ^ k)⁻¹
          = (h : ℝ) * ((q : ℝ) * |α - p / q|) := by rw [← e2]; ring
        _ ≤ (q : ℝ) ^ ν * ((q : ℝ) * (q : ℝ) ^ (-κ)) :=
            mul_le_mul hcof (mul_le_mul_of_nonneg_left hlt.le hqpos.le) (by positivity)
              (by positivity)
    have hnorm : (q : ℝ) ^ (-ε) ≤
        ‖fun l => (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-(ε / 2)) := by
      have h1 := vec_norm_le (q : ℤ) p
      have h2 : max |(((q : ℤ) : ℤ) : ℝ)| |(p : ℝ)| ≤ B * q := by
        refine max_le ?_ hpabs
        rw [Int.cast_natCast, abs_of_pos hqpos]
        exact le_mul_of_one_le_left hqpos.le hB1
      have h3 : ‖fun l => (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ≤ (q : ℝ) * q :=
        (h1.trans h2).trans (mul_le_mul_of_nonneg_right hBq hqpos.le)
      have h5 := vec_norm_pos hxy
      have e4 : (q : ℝ) ^ (-ε) = ((q : ℝ) * q) ^ (-(ε / 2)) := by
        rw [Real.mul_rpow hqpos.le hqpos.le, ← Real.rpow_add hqpos]
        congr 1
        ring
      rw [e4]
      exact Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -(ε / 2) ≤ 0)
        (Set.mem_Ioi.mpr h5) (Set.mem_Ioi.mpr (mul_pos hqpos hqpos)) h3
    have hprod : (∏ i, |∑ l, (![![1, 0], ![α, -1]] : Fin 2 → Fin 2 → ℝ) i l *
          (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℝ)|) *
        (∏ p' ∈ primesOf g, ∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[(p' : ℕ)]) i l *
          (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℚ_[(p' : ℕ)])‖) ≤
        ‖fun l => (((![(q : ℤ), p] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-(ε / 2)) := by
      rw [hinf]
      exact ((mul_le_mul_of_nonneg_left hfin (by positivity)).trans hbound).trans hnorm
    obtain ⟨a, ha, hline⟩ := hE ![(q : ℤ), p] (vec_ne_zero hxy) hprod
    have hline' : a 0 * (q : ℚ) + a 1 * (p : ℚ) = 0 := by
      simpa [Fin.sum_univ_two] using hline
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq0'
    have ha1 : a 1 ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hline'
      have h0 : a 0 = 0 := (mul_eq_zero.mp hline').resolve_right hqQ
      apply hE0 a ha
      funext i
      fin_cases i
      · exact h0
      · exact h1
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    rw [div_eq_div_iff ha1 hqQ]
    linear_combination -hline'

/-- **Theorem 4.2 of the source (Thue, Siegel, Roth)**, given the transcribed Subspace Theorem:
for a real algebraic `α` and `ε > 0`, the set of `p/q ∈ ℚ` with `|α − p/q| < q^(−2−ε)` is finite.
The case `g = 1`, `ν = 1` of `ridout_cofactor_finite` (no finite place). -/
@[blueprint (title := "Roth's theorem (source Theorem 4.2) from the transcribed Subspace Theorem")]
theorem roth_of_subspace (hS : SubspaceTheoremQ) {α : ℝ} (hα : IsAlgebraic ℚ α) {ε : ℝ}
    (hε : 0 < ε) :
    {r : ℚ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ r = (p : ℚ) / (q : ℚ) ∧
        |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-2 - ε)}.Finite := by
  refine (ridout_cofactor_finite hS (g := 1) le_rfl hα (ν := 1) (κ := 2 + ε) zero_le_one
    (by linarith)).subset ?_
  rintro r ⟨p, q, hq, rfl, hlt⟩
  have e : q * 1 ^ 0 = q := by simp
  refine ⟨p, q, 0, hq, ?_, ?_, ?_⟩
  · rw [e, Real.rpow_one]
  · rw [e]
  · rw [e, neg_add']
    exact hlt

/-- **Theorem 4.3 of the source (Ridout)**, given the transcribed Subspace Theorem: for `g ≥ 2`,
a real algebraic `α` and `ε > 0`, the set of `p/q ∈ ℚ` with `q = g^k` and `|α − p/q| < q^(−1−ε)`
is finite.  The case `h = 1`, `ν = 0` of `ridout_cofactor_finite`; the set of primes is the set
of prime divisors of `g`, any `g`. -/
@[blueprint (title := "Ridout's theorem for every base (source Theorem 4.3) from the transcribed Subspace Theorem")]
theorem ridout_of_subspace (hS : SubspaceTheoremQ) {g : ℕ} (hg : 2 ≤ g) {α : ℝ}
    (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | ∃ (p : ℤ) (k : ℕ), r = (p : ℚ) / (g : ℚ) ^ k ∧
        |α - (p : ℝ) / (g : ℝ) ^ k| < ((g : ℝ) ^ k) ^ (-1 - ε)}.Finite := by
  refine (ridout_cofactor_finite hS (g := g) (by omega) hα (ν := 0) (κ := 1 + ε) le_rfl
    (by linarith)).subset ?_
  rintro r ⟨p, k, rfl, hlt⟩
  have e : ((1 * g ^ k : ℕ) : ℝ) = (g : ℝ) ^ k := by rw [one_mul, Nat.cast_pow]
  have e' : ((1 * g ^ k : ℕ) : ℚ) = (g : ℚ) ^ k := by rw [one_mul, Nat.cast_pow]
  refine ⟨p, 1, k, one_pos, ?_, ?_, ?_⟩
  · rw [Real.rpow_zero, Nat.cast_one]
  · rw [e']
  · rw [e, neg_add']
    exact hlt

/-! ### The two Ridout-type Props of the `√2` lane -/

/-- A finite set of rationals stays at a positive distance from an irrational number. -/
theorem exists_const_of_finite {y : ℝ} (hirr : Irrational y) {R : Set ℚ} (hR : R.Finite) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ r ∈ R, c ≤ |y - (r : ℝ)| := by
  classical
  have key : ∀ F : Finset ℚ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ r ∈ F, c ≤ |y - (r : ℝ)| := by
    intro F
    refine Finset.induction_on F ⟨1, one_pos, le_rfl, by simp⟩ ?_
    intro a s _ ih
    obtain ⟨c, hc, hc1, hcs⟩ := ih
    have ha : 0 < |y - (a : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_rat a))
    refine ⟨min c |y - (a : ℝ)|, lt_min hc ha, (min_le_left _ _).trans hc1, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcs r hr)
  obtain ⟨c, hc, hc1, hcF⟩ := key hR.toFinset
  exact ⟨c, hc, hc1, fun r hr => hcF r (hR.mem_toFinset.mpr hr)⟩

/-- **`RidoutCofactorTwo` (the `√2` lane's cofactor form of Ridout's theorem) is a case of the
cited theorem**: `g = 2` in `ridout_cofactor_finite`; the finitely many exceptional rationals are
at a positive distance from the irrational `y`, which gives the constant. -/
@[blueprint (title := "The sqrt-2 lane's Ridout cofactor Prop follows from the transcribed Subspace Theorem")]
theorem ridoutCofactorTwo_of_subspace (hS : SubspaceTheoremQ) :
    SqrtTwoRoutes.RidoutEscape.RidoutCofactorTwo := by
  intro y halg hirr ν κ hν _ hκ
  obtain ⟨c, hc, hc1, hcR⟩ := exists_const_of_finite hirr
    (ridout_cofactor_finite hS (g := 2) (by norm_num) halg hν hκ)
  refine ⟨c, hc, fun p h u hh hcof => ?_⟩
  have hq1 : (1 : ℝ) ≤ ((h * 2 ^ u : ℕ) : ℝ) := by
    have : 1 ≤ h * 2 ^ u := Nat.mul_pos hh (pow_pos (by norm_num) u)
    exact_mod_cast this
  have hqpos : (0 : ℝ) < ((h * 2 ^ u : ℕ) : ℝ) := by linarith
  have hqκ : (1 : ℝ) ≤ ((h * 2 ^ u : ℕ) : ℝ) ^ κ := Real.one_le_rpow hq1 (by linarith)
  by_cases hlt : |y - (p : ℝ) / ((h * 2 ^ u : ℕ) : ℝ)| < ((h * 2 ^ u : ℕ) : ℝ) ^ (-κ)
  · have hmem := hcR ((p : ℚ) / ((h * 2 ^ u : ℕ) : ℚ)) ⟨p, h, u, hh, hcof, rfl, hlt⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hmem
    exact (div_le_self hc.le hqκ).trans hmem
  · have hge : ((h * 2 ^ u : ℕ) : ℝ) ^ (-κ) ≤ |y - (p : ℝ) / ((h * 2 ^ u : ℕ) : ℝ)| :=
      not_lt.mp hlt
    have e : (1 : ℝ) / ((h * 2 ^ u : ℕ) : ℝ) ^ κ = ((h * 2 ^ u : ℕ) : ℝ) ^ (-κ) := by
      rw [Real.rpow_neg hqpos.le, one_div]
    have hstep : c / ((h * 2 ^ u : ℕ) : ℝ) ^ κ ≤ 1 / ((h * 2 ^ u : ℕ) : ℝ) ^ κ :=
      div_le_div_of_nonneg_right hc1 (by linarith)
    exact (hstep.trans (le_of_eq e)).trans hge

/-- **`RidoutDyadic` is the cofactor-free case of `RidoutCofactorTwo`** (`h = 1`, `ν = 0`,
`κ = 1 + ε`).  An edge between two cited Props of the `√2` lane. -/
theorem ridoutDyadic_of_cofactorTwo (hR : SqrtTwoRoutes.RidoutEscape.RidoutCofactorTwo) :
    SqrtTwoRoutes.PairWindow.RidoutDyadic := by
  intro y halg hirr ε hε
  obtain ⟨c, hc, hcR⟩ := hR y halg hirr 0 (1 + ε) le_rfl zero_le_one (by linarith)
  refine ⟨c, hc, fun P u => ?_⟩
  have h := hcR P 1 u one_pos (by rw [Real.rpow_zero, Nat.cast_one])
  have e : ((1 * 2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ u := by
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 : ℝ) ^ u) ^ (1 + ε) = (2 : ℝ) ^ ((1 + ε) * u) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [e, e2] at h
  exact h

/-- **`RidoutDyadic` (the `√2` lane's dyadic Ridout Prop) is a case of the cited theorem.** -/
@[blueprint (title := "The sqrt-2 lane's dyadic Ridout Prop follows from the transcribed Subspace Theorem")]
theorem ridoutDyadic_of_subspace (hS : SubspaceTheoremQ) :
    SqrtTwoRoutes.PairWindow.RidoutDyadic :=
  ridoutDyadic_of_cofactorTwo (ridoutCofactorTwo_of_subspace hS)

end NormalNumbers.ConjecturePoolDigits.TwistRidout
