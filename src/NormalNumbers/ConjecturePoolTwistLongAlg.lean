/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistLongRat
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Algebraic irrational twists have no long runs

`ConjecturePoolTwistLongRat` shows that a twist which is a rational number `p / q` (`q` odd) has no
long runs from some row on.  The same holds for every twist that is an algebraic irrational number
of `ℚ_3`, for instance a 3-adic square root of 7, given the two-variable case of the `p`-adic
Subspace Theorem with one algebraic coefficient at the place 3.

* `RidoutThree`: the cited theorem, as a hypothesis `Prop` (never asserted).
* `IsExpansion d α`: the digit sequence `d` is the 3-adic expansion of `α`
  (`‖α - digitsVal d B‖ ≤ 3^(-B)` for every `B`).
* `long_site_bound_alg`: the arithmetic core.  A long site of a twist `c` that agrees with `α`
  modulo `3^height N`, with `L ≥ εN`, forces `2^L ≤ K`, a constant depending on `α` and `ε` only.
* `algTwist_longSites_eq_empty`: for `δ > 0`, from some row `N₀` on, `longSites c N r L = ∅` for
  every such `c`, every scale `r ≥ 1` and every `L ≥ δN`.
* `zoneWeight_alg_iff_shortRunsVanishAt`, `zoneWeight_alg_iff_middle`: for an algebraic irrational
  twist, `ZoneWeight` is exactly the vanishing of its short runs, and of its middle runs.
* `ridoutThree_rat_of_schlickewei`: at a rational `α` the statement of `RidoutThree` follows from
  `TwistStack.SchlickeweiTwoThree`, so the two cited Props agree where they overlap.
* `exists_isExpansion`, `exists_algTwist`: every 3-adic integer has a digit sequence, and a 3-adic
  square root of 7 is an algebraic irrational unit, so the class is not empty.

## Proof of the bound

At a long site `(n, j)` with anchor row `κ` and signed residue `s` (`c 2^κ ≡ s` modulo `3^j`,
`|s| = D` odd, `3 · 2^L D ≤ 3^j`), the point `(x, y) = (2^κ, s)` has
`|x| |y| · |x|_2 |y|_2 · |α x - y|_3 |x|_3 ≤ 2^κ D · 2^(-κ) · 3^(-j) ≤ 2^(-L) / 3`, which is below
`max(|x|, |y|)^(-ε) ≥ 2^(-εN)` once `L ≥ εN`.  So the point lies on one of finitely many lines
`a₁ X + a₂ Y = 0`.  On such a line `(a₁ + a₂ α) 2^κ = a₂ (α 2^κ - s)`, so
`|a₁ + a₂ α|_3 ≤ |a₂|_3 3^(-j)`; the left side is not zero because `α` is irrational, which bounds
`3^j`, hence `2^L`.

## The cited theorem

Schlickewei's `p`-adic Subspace Theorem (H. P. Schlickewei, *The 𝔭-adic Thue-Siegel-Roth-Schmidt
theorem*, Arch. Math. 29 (1977), 267-270), in the form of Bilu's survey *The many faces of the
Subspace Theorem* (Séminaire Bourbaki 967, arXiv:0907.2098), Theorem 2.3, as quoted in the
docstring of `TwistStack.SchlickeweiTwoThree`: linear forms with algebraic coefficients at each
place of `S`.  `RidoutThree` is the case `S = {∞, 2, 3}`, `m = 2`, with the forms `X, Y` at `∞` and
at `2`, and `α X - Y, X` at `3`, where `α ∈ ℚ_3` is algebraic over `ℚ` (an algebraic number together
with the extension of the 3-adic absolute value given by its embedding in `ℚ_3`); strict
inequality (weaker).  For two variables this is the `p`-adic form of Roth's theorem with
restricted numerators and denominators, in the direction of Ridout's theorem.  Transcription
status (2026-12-06): Bilu's text was not read; the Prop is a *theorem* given
`TwistSubspaceSource.SubspaceTheoremQ` (Waldschmidt 2009, Theorem 4.4, read from the PDF), whose
forms have "algebraic coefficients in the completion of `ℚ` at `v`", the convention used here.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistLongAlg

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistRuns TwistStack TwistLongRuns
  TwistLongNat TwistLongRat TwistGap Filter

/-! ### The cited theorem -/

/-- **The `p`-adic Subspace Theorem for `S = {∞, 2, 3}` in two variables, with one algebraic
coefficient at `3`**, as a literature hypothesis (never asserted).  For `α ∈ ℚ_3` algebraic over
`ℚ` and `ε > 0`, the nonzero integer points `(x, y)` with
`|x| |y| · |x|_2 |y|_2 · |α x - y|_3 |x|_3 < max(|x|, |y|)^(-ε)` lie on finitely many lines through
the origin: there is a finite set `E` of nonzero rational covectors such that each such point is
annihilated by one of them. -/
def RidoutThree : Prop :=
  ∀ α : ℚ_[3], IsAlgebraic ℚ α → ∀ ε : ℝ, 0 < ε →
    ∃ E : Finset (ℚ × ℚ), (∀ a ∈ E, a ≠ 0) ∧
      ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
        |(x:ℝ)| * |(y:ℝ)| * ((padicNorm 2 (x:ℚ) : ℚ) : ℝ) * ((padicNorm 2 (y:ℚ) : ℚ) : ℝ) *
            (‖α * (x : ℚ_[3]) - (y : ℚ_[3])‖ * ((padicNorm 3 (x:ℚ) : ℚ) : ℝ))
          < (max |(x:ℝ)| |(y:ℝ)|) ^ (-ε) →
        ∃ a ∈ E, a.1 * (x:ℚ) + a.2 * (y:ℚ) = 0

/-- **Consistency of the two cited Props.**  At a rational `α = q` the conclusion of `RidoutThree`
follows from `TwistStack.SchlickeweiTwoThree` (two variables, the forms `X, Y` at `∞` and at `2`,
`qX - Y, X` at `3`).  So `RidoutThree` adds to the rational Prop exactly the irrational algebraic
coefficients; on rational coefficients the two transcriptions use the same conventions. -/
theorem ridoutThree_rat_of_schlickewei (hS : SchlickeweiTwoThree) (q : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (ℚ × ℚ), (∀ a ∈ E, a ≠ 0) ∧
      ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
        |(x:ℝ)| * |(y:ℝ)| * ((padicNorm 2 (x:ℚ) : ℚ) : ℝ) * ((padicNorm 2 (y:ℚ) : ℚ) : ℝ) *
            (‖(q : ℚ_[3]) * (x : ℚ_[3]) - (y : ℚ_[3])‖ * ((padicNorm 3 (x:ℚ) : ℚ) : ℝ))
          < (max |(x:ℝ)| |(y:ℝ)|) ^ (-ε) →
        ∃ a ∈ E, a.1 * (x:ℚ) + a.2 * (y:ℚ) = 0 := by
  classical
  have h0 : LinearIndependent ℚ (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    exact ⟨e0, e1⟩
  have h3 : LinearIndependent ℚ (![![q, -1], ![1, 0]] : Fin 2 → Fin 2 → ℚ) := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    subst e1
    simp at e0
    exact ⟨rfl, e0⟩
  obtain ⟨E', hE'0, hE'⟩ := hS (Fin 2) (by simp) _ _ _ h0 h0 h3 ε hε
  refine ⟨E'.image (fun a => (a 0, a 1)), ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    intro h
    apply hE'0 a' ha'
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    funext i
    fin_cases i
    · exact h1
    · exact h2
  · intro x y hxy hlt
    have hy' : (![x, y] : Fin 2 → ℤ) ≠ 0 := by
      intro h
      rcases hxy with hx | hy
      · exact hx (by simpa using congrFun h 0)
      · exact hy (by simpa using congrFun h 1)
    have hprod : ((∏ i, |∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) i l *
          ((![x, y] : Fin 2 → ℤ) l : ℚ)|) *
        (∏ i, padicNorm 2 (∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) i l *
          ((![x, y] : Fin 2 → ℤ) l : ℚ))) *
        (∏ i, padicNorm 3 (∑ l, (![![q, -1], ![1, 0]] : Fin 2 → Fin 2 → ℚ) i l *
          ((![x, y] : Fin 2 → ℤ) l : ℚ))) : ℚ) =
        |(x:ℚ)| * |(y:ℚ)| * (padicNorm 2 (x:ℚ) * padicNorm 2 (y:ℚ)) *
          (padicNorm 3 (q * (x:ℚ) - (y:ℚ)) * padicNorm 3 (x:ℚ)) := by
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, zero_add]
      congr 3
      ring
    have hnorm_le : ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ≤ max |(x:ℝ)| |(y:ℝ)| := by
      rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
      intro i
      fin_cases i
      · simp
      · simp
    have hnorm_pos : 0 < ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ := by
      rw [norm_pos_iff]
      intro h
      apply hy'
      funext i
      have := congrFun h i
      simpa using this
    have e : (q : ℚ_[3]) * (x : ℚ_[3]) - (y : ℚ_[3]) = (((q * (x:ℚ) - (y:ℚ) : ℚ)) : ℚ_[3]) := by
      push_cast
      ring
    rw [e, Padic.eq_padicNorm] at hlt
    obtain ⟨a, ha, hline⟩ := hE' ![x, y] hy' (by
      rw [hprod]
      have h1 : (max |(x:ℝ)| |(y:ℝ)|) ^ (-ε) ≤
          ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-ε) :=
        Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -ε ≤ 0)
          (Set.mem_Ioi.mpr hnorm_pos) (Set.mem_Ioi.mpr (lt_of_lt_of_le hnorm_pos hnorm_le))
          hnorm_le
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le hlt h1)
      push_cast
      ring)
    refine ⟨(a 0, a 1), Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    simpa [Fin.sum_univ_two] using hline

/-- The digit sequence `d` is the 3-adic expansion of `α`. -/
def IsExpansion (d : ℕ → Fin 3) (α : ℚ_[3]) : Prop :=
  ∀ B : ℕ, ‖α - (digitsVal d B : ℚ_[3])‖ ≤ (3:ℝ)^(-(B:ℤ))

/-! ### The arithmetic core -/

private theorem norm_two_pow (κ : ℕ) : ‖((2:ℚ_[3]))^κ‖ = 1 := by
  have h : ‖((2:ℕ) : ℚ_[3])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num)
  have h' : ‖(2:ℚ_[3])‖ = 1 := by exact_mod_cast h
  rw [norm_pow, h', one_pow]

/-- The arithmetic core: a long site, of length `L ≥ εN`, of a twist `c` that agrees with an
algebraic irrational `α` modulo `3^height N` bounds `2^L` by a constant. -/
theorem long_site_bound_alg (hR : RidoutThree) {α : ℚ_[3]} (hα : IsAlgebraic ℚ α)
    (hirr : ∀ q : ℚ, (q : ℚ_[3]) ≠ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ c N r L : ℕ, ¬ 3 ∣ c → 1 ≤ r → ε * N ≤ L →
      ‖α - (c : ℚ_[3])‖ ≤ (3:ℝ)^(-(height N : ℤ)) → (longSites c N r L).Nonempty →
      (2:ℝ)^L ≤ K := by
  classical
  obtain ⟨E, hE0, hE⟩ := hR α hα ε hε
  refine ⟨∑ a ∈ E, ‖(a.2 : ℚ_[3])‖ / ‖(a.1 : ℚ_[3]) + (a.2 : ℚ_[3]) * α‖, ?_⟩
  intro c N r L hc hr hL hexp hne
  obtain ⟨site, hsite⟩ := hne
  obtain ⟨n, j⟩ := site
  obtain ⟨hκn, hnN, hj, hpow, -, hodd, -, hlong⟩ := long_facts hc hr hsite
  simp only at hκn hnN hj hpow hodd hlong
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = anc c j n := ⟨_, rfl⟩
  rw [← hκ] at hκn hodd hlong
  obtain ⟨D, hD⟩ : ∃ D, D = dist3 c j κ := ⟨_, rfl⟩
  rw [← hD] at hodd hlong
  have hD0 : 0 < D := by rw [hD]; exact dist3_pos hc hj
  have hD2 : 2 * D < 3^j := by rw [hD]; exact two_dist3_lt c j κ
  obtain ⟨s, hs⟩ : ∃ s, s = sres c j κ := ⟨_, rfl⟩
  have habs : |s| = (D:ℤ) := by rw [hs, hD]; exact abs_sres c j κ
  have hmod : (c:ℤ) * 2^κ ≡ s [ZMOD 3^j] := by rw [hs]; exact sres_modEq c j κ
  have hjH : j ≤ height N := Nat.le_log_of_pow_le (by decide) hpow
  have h3j : (0:ℝ) < (3:ℝ)^j := by positivity
  have hzj : (3:ℝ)^(-(j:ℤ)) = ((3:ℝ)^j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  -- `α 2^κ` is within `3^(-j)` of `s`
  have hkey : ‖α * (((2:ℤ)^κ : ℤ) : ℚ_[3]) - (s : ℚ_[3])‖ ≤ ((3:ℝ)^j)⁻¹ := by
    have hdvd : ((3^j : ℕ) : ℤ) ∣ (c:ℤ) * 2^κ - s := by
      have := (Int.modEq_iff_dvd.mp hmod.symm)
      push_cast
      exact this
    have h1 : ‖(((c:ℤ) * 2^κ - s : ℤ) : ℚ_[3])‖ ≤ ((3:ℝ)^j)⁻¹ := by
      have := (Padic.norm_int_le_pow_iff_dvd (p := 3) ((c:ℤ) * 2^κ - s) j).mpr
        (by exact_mod_cast hdvd)
      rw [← hzj]
      exact_mod_cast this
    have h2 : ‖(α - (c : ℚ_[3])) * (2:ℚ_[3])^κ‖ ≤ ((3:ℝ)^j)⁻¹ := by
      rw [norm_mul, norm_two_pow, mul_one]
      refine hexp.trans ?_
      rw [← hzj]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : α * (((2:ℤ)^κ : ℤ) : ℚ_[3]) - (s : ℚ_[3]) =
        (α - (c : ℚ_[3])) * (2:ℚ_[3])^κ + (((c:ℤ) * 2^κ - s : ℤ) : ℚ_[3]) := by
      push_cast
      ring
    rw [e]
    exact (Padic.nonarchimedean _ _).trans (max_le h2 h1)
  -- the product of the six factors
  have hx : |((((2:ℤ)^κ : ℤ)) : ℝ)| = (2:ℝ)^κ := by
    push_cast
    exact abs_of_pos (by positivity)
  have hy : |(s:ℝ)| = (D:ℝ) := by
    have : ((|s| : ℤ) : ℝ) = (D:ℝ) := by exact_mod_cast habs
    rw [← this, Int.cast_abs]
  have hp2x : ((padicNorm 2 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) ≤ ((2:ℝ)^κ)⁻¹ := by
    have h1 := padicNorm_two_le (x := (2:ℤ)^κ) (t := κ) (dvd_refl _)
    have h2 := (Rat.cast_le (K := ℝ)).mpr h1
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] at h2
    exact h2
  have hp2y : ((padicNorm 2 (s:ℚ) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int (p := 2) s
  have hp3x : ((padicNorm 3 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast padicNorm.of_int (p := 3) ((2:ℤ)^κ)
  have hn2x : (0:ℝ) ≤ ((padicNorm 2 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast padicNorm.nonneg _
  have hn2y : (0:ℝ) ≤ ((padicNorm 2 (s:ℚ) : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
  have hn3x : (0:ℝ) ≤ ((padicNorm 3 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast padicNorm.nonneg _
  have h2κ : (0:ℝ) < (2:ℝ)^κ := by positivity
  have hDr : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD0
  have hprod : |((((2:ℤ)^κ : ℤ)) : ℝ)| * |(s:ℝ)| *
      ((padicNorm 2 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) * ((padicNorm 2 (s:ℚ) : ℚ) : ℝ) *
        (‖α * (((2:ℤ)^κ : ℤ) : ℚ_[3]) - (s : ℚ_[3])‖ *
          ((padicNorm 3 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ)) ≤ (D:ℝ) * ((3:ℝ)^j)⁻¹ := by
    rw [hx, hy]
    have e1 : (2:ℝ)^κ * (D:ℝ) * ((padicNorm 2 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) ≤
        (2:ℝ)^κ * (D:ℝ) * ((2:ℝ)^κ)⁻¹ := mul_le_mul_of_nonneg_left hp2x (by positivity)
    have e2 : (2:ℝ)^κ * (D:ℝ) * ((2:ℝ)^κ)⁻¹ = (D:ℝ) := by field_simp
    have e3 : (2:ℝ)^κ * (D:ℝ) * ((padicNorm 2 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) *
        ((padicNorm 2 (s:ℚ) : ℚ) : ℝ) ≤ (D:ℝ) * 1 :=
      mul_le_mul (e1.trans e2.le) hp2y hn2y hDr.le
    have e4 : ‖α * (((2:ℤ)^κ : ℤ) : ℚ_[3]) - (s : ℚ_[3])‖ *
        ((padicNorm 3 ((((2:ℤ)^κ : ℤ)) : ℚ) : ℚ) : ℝ) ≤ ((3:ℝ)^j)⁻¹ * 1 :=
      mul_le_mul hkey hp3x hn3x (by positivity)
    calc _ ≤ ((D:ℝ) * 1) * (((3:ℝ)^j)⁻¹ * 1) :=
          mul_le_mul e3 e4 (mul_nonneg (norm_nonneg _) hn3x) (by positivity)
      _ = (D:ℝ) * ((3:ℝ)^j)⁻¹ := by ring
  have hlongR : 3 * (2:ℝ)^L * (D:ℝ) ≤ (3:ℝ)^j := by exact_mod_cast hlong
  have h2L : (0:ℝ) < (2:ℝ)^L := by positivity
  have hsmall : (D:ℝ) * ((3:ℝ)^j)⁻¹ < ((2:ℝ)^L)⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h3j, ← div_eq_inv_mul, lt_div_iff₀ h2L]
    nlinarith
  have hmaxpos : (0:ℝ) < max |((((2:ℤ)^κ : ℤ)) : ℝ)| |(s:ℝ)| := by
    rw [hx]
    exact lt_max_of_lt_left h2κ
  have hmaxle : max |((((2:ℤ)^κ : ℤ)) : ℝ)| |(s:ℝ)| ≤ (2:ℝ)^N := by
    rw [hx, hy]
    apply max_le
    · exact pow_le_pow_right₀ (by norm_num) (hκn.trans hnN)
    · have h1 : D ≤ 2^N := by omega
      exact_mod_cast h1
  have hrhs : ((2:ℝ)^L)⁻¹ ≤ (max |((((2:ℤ)^κ : ℤ)) : ℝ)| |(s:ℝ)|) ^ (-ε) := by
    have h1 : ((2:ℝ)^N) ^ (-ε) ≤ (max |((((2:ℤ)^κ : ℤ)) : ℝ)| |(s:ℝ)|) ^ (-ε) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -ε ≤ 0)
        (Set.mem_Ioi.mpr hmaxpos) (Set.mem_Ioi.mpr (by positivity)) hmaxle
    have h2 : ((2:ℝ)^N) ^ (-ε) = (2:ℝ) ^ (-(ε * (N:ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have h3 : ((2:ℝ)^L)⁻¹ = (2:ℝ) ^ (-(L:ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [h3]
    rw [h2] at h1
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h1
  obtain ⟨a, haE, hline⟩ := hE ((2:ℤ)^κ) s (Or.inl (by positivity))
    (lt_of_le_of_lt hprod (lt_of_lt_of_le hsmall hrhs))
  -- on the line `a`
  have hline' : (a.1 : ℚ_[3]) * (((2:ℤ)^κ : ℤ) : ℚ_[3]) + (a.2 : ℚ_[3]) * (s : ℚ_[3]) = 0 := by
    have := congrArg (fun q : ℚ => (q : ℚ_[3])) hline
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : ℚ_[3], w = (a.1 : ℚ_[3]) + (a.2 : ℚ_[3]) * α := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [hw] at h0
    by_cases ha2 : a.2 = 0
    · rw [ha2] at h0
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h0
      exact hE0 a haE (Prod.ext h0 ha2)
    · have ha2' : (a.2 : ℚ_[3]) ≠ 0 := by exact_mod_cast ha2
      apply hirr (-a.1 / a.2)
      push_cast
      field_simp
      linear_combination -h0
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hident : w * (2:ℚ_[3])^κ =
      (a.2 : ℚ_[3]) * (α * (((2:ℤ)^κ : ℤ) : ℚ_[3]) - (s : ℚ_[3])) := by
    rw [hw]
    push_cast at hline' ⊢
    linear_combination hline'
  have hnorm : ‖w‖ ≤ ‖(a.2 : ℚ_[3])‖ * ((3:ℝ)^j)⁻¹ := by
    have h1 : ‖w * (2:ℚ_[3])^κ‖ = ‖w‖ := by rw [norm_mul, norm_two_pow, mul_one]
    rw [← h1, hident, norm_mul]
    exact mul_le_mul_of_nonneg_left hkey (norm_nonneg _)
  have h3jle : (3:ℝ)^j ≤ ‖(a.2 : ℚ_[3])‖ / ‖w‖ := by
    rw [le_div_iff₀ hwnorm]
    rw [← div_eq_mul_inv, le_div_iff₀ h3j] at hnorm
    linarith
  have hterm : ‖(a.2 : ℚ_[3])‖ / ‖w‖ ≤
      ∑ a ∈ E, ‖(a.2 : ℚ_[3])‖ / ‖(a.1 : ℚ_[3]) + (a.2 : ℚ_[3]) * α‖ := by
    rw [hw]
    exact Finset.single_le_sum
      (f := fun a : ℚ × ℚ => ‖(a.2 : ℚ_[3])‖ / ‖(a.1 : ℚ_[3]) + (a.2 : ℚ_[3]) * α‖)
      (fun b _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) haE
  have hD1 : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD0
  have h2L3 : (2:ℝ)^L ≤ (3:ℝ)^j := by nlinarith
  exact h2L3.trans (h3jle.trans hterm)

/-! ### No long runs -/

/-- **Algebraic irrational twists have no long runs** (given the cited theorem).  Let `α ∈ ℚ_3` be
algebraic over `ℚ` and not rational, `δ > 0`.  From some row `N₀` on, every twist `c` prime to 3
that agrees with `α` modulo `3^height N` has `longSites c N r L = ∅` for every scale `r ≥ 1` and
every `L ≥ δN`. -/
@[blueprint (title := "Algebraic irrational 3-adic twists have no long runs (from the two-variable p-adic Subspace Theorem)")]
theorem algTwist_longSites_eq_empty (hR : RidoutThree) {α : ℚ_[3]} (hα : IsAlgebraic ℚ α)
    (hirr : ∀ q : ℚ, (q : ℚ_[3]) ≠ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ c N r L : ℕ, N₀ ≤ N → ¬ 3 ∣ c → 1 ≤ r → δ * N ≤ L →
      ‖α - (c : ℚ_[3])‖ ≤ (3:ℝ)^(-(height N : ℤ)) → longSites c N r L = ∅ := by
  obtain ⟨K, hK⟩ := long_site_bound_alg hR hα hirr hδ
  have ha1 : (1:ℝ) < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ha1).eventually_gt_atTop K)
  refine ⟨N₀, fun c N r L hN hc hr hL hexp => ?_⟩
  by_contra hne
  have h1 := hK c N r L hc hr hL hexp (Finset.nonempty_iff_ne_empty.mpr hne)
  have h2 := hN₀ N hN
  have h3 : ((2:ℝ)^δ)^N ≤ (2:ℝ)^L := by
    rw [← Real.rpow_natCast ((2:ℝ)^δ) N, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 L]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
  linarith

/-! ### For algebraic irrational twists, `ZoneWeight` is a short-run statement -/

/-- **For an algebraic irrational twist, `ZoneWeight` is exactly the vanishing of its short runs**
(given the cited theorem). -/
@[blueprint (title := "For an algebraic irrational 3-adic twist, no atom at 0 is exactly the vanishing of its short runs")]
theorem zoneWeight_alg_iff_shortRunsVanishAt (hR : RidoutThree) {d : ℕ → Fin 3}
    (hd : d 0 ≠ 0) {α : ℚ_[3]} (hα : IsAlgebraic ℚ α) (hirr : ∀ q : ℚ, (q : ℚ_[3]) ≠ α)
    (hexp : IsExpansion d α) : ZoneWeight d ↔ ShortRunsVanishAt d := by
  refine ⟨shortRunsVanishAt_of_zoneWeight, ?_⟩
  intro h ε hε
  obtain ⟨r, hr, δ, hδ, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := algTwist_longSites_eq_empty hR hα hirr hδ
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop N₀, eventually_ge_atTop 2] with N hN hNge hN2
  have hlong : longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊ = ∅ :=
    hN₀ _ N r _ hNge (not_three_dvd_digitsVal hd hN2) hr (Nat.le_ceil _) (hexp (height N))
  rw [hlong, Finset.sdiff_empty] at hN
  exact hN

/-- For an algebraic irrational twist, `ZoneWeight` is exactly the vanishing of its middle runs. -/
theorem zoneWeight_alg_iff_middle (hR : RidoutThree) {d : ℕ → Fin 3}
    (hd : d 0 ≠ 0) {α : ℚ_[3]} (hα : IsAlgebraic ℚ α) (hirr : ∀ q : ℚ, (q : ℚ_[3]) ≠ α)
    (hexp : IsExpansion d α) : ZoneWeight d ↔ MiddleRunsVanishAt d :=
  (zoneWeight_alg_iff_shortRunsVanishAt hR hd hα hirr hexp).trans
    (shortRunsVanishAt_iff_middle hd)

/-! ### The class is not empty -/

/-- Every 3-adic integer has a digit sequence. -/
theorem exists_isExpansion (x : ℤ_[3]) : ∃ d : ℕ → Fin 3, IsExpansion d (x : ℚ_[3]) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin 3, ∀ i, (d i : ℕ) = (x.appr (i+1) / 3^i) % 3 :=
    ⟨fun i => ⟨(x.appr (i+1) / 3^i) % 3, Nat.mod_lt _ (by norm_num)⟩, fun _ => rfl⟩
  have hval : ∀ B, digitsVal d B = x.appr B := by
    intro B
    induction B with
    | zero =>
      have h := PadicInt.appr_lt x 0
      simp only [pow_zero, Nat.lt_one_iff] at h
      simp [digitsVal, h]
    | succ B ih =>
      have h1 := PadicInt.appr_lt x (B+1)
      have h3 := PadicInt.dvd_appr_sub_appr x B (B+1) (Nat.le_add_right B 1)
      have h4 : x.appr B ≤ x.appr (B+1) := PadicInt.appr_mono x (Nat.le_add_right B 1)
      have h5 := PadicInt.appr_lt x B
      obtain ⟨t, ht⟩ := h3
      have h6 : x.appr (B+1) = x.appr B + 3^B * t := by omega
      have ht3 : t < 3 := by
        have h7 : 3^B * t < 3^B * 3 := by
          rw [← pow_succ]
          omega
        exact Nat.lt_of_mul_lt_mul_left h7
      have h8 : x.appr (B+1) / 3^B = t := by
        rw [h6, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h5, zero_add]
      have h9 : (d B : ℕ) = t := by rw [hd, h8, Nat.mod_eq_of_lt ht3]
      have h10 : digitsVal d (B+1) = digitsVal d B + (d B : ℕ) * 3^B := by
        unfold digitsVal
        rw [Finset.sum_range_succ]
      rw [h10, ih, h9, h6, Nat.mul_comm]
  refine ⟨d, fun B => ?_⟩
  rw [hval]
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (x - (x.appr B : ℤ_[3])) B).mpr
    (PadicInt.appr_spec B x)
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
  exact_mod_cast h

/-- A 3-adic square root of 7 (Hensel's lemma at `1`); it is a unit. -/
theorem exists_sqrt_seven : ∃ z : ℤ_[3], z^2 = 7 ∧ ‖z‖ = 1 := by
  have h6 : ‖((-6 : ℤ) : ℤ_[3])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd (p := 3) (-6)).mpr (by norm_num)
  have hunit : ∀ k : ℤ, ¬ (3:ℤ) ∣ k → ‖(k : ℤ_[3])‖ = 1 := by
    intro k hk
    have h1 : ¬ ‖(k : ℤ_[3])‖ < 1 := fun h =>
      hk (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p := 3) k).mp h)
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
  have h2 : ‖((2 : ℤ) : ℤ_[3])‖ = 1 := hunit 2 (by norm_num)
  have h7 : ‖((7 : ℤ) : ℤ_[3])‖ = 1 := hunit 7 (by norm_num)
  have hF : Polynomial.aeval (1 : ℤ_[3])
      (Polynomial.X^2 - Polynomial.C (7 : ℤ_[3]) : Polynomial ℤ_[3]) = ((-6 : ℤ) : ℤ_[3]) := by
    simp
    norm_num
  have hF' : Polynomial.aeval (1 : ℤ_[3])
      (Polynomial.derivative (Polynomial.X^2 - Polynomial.C (7 : ℤ_[3]) : Polynomial ℤ_[3])) =
        ((2 : ℤ) : ℤ_[3]) := by
    simp
    norm_num
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[3])
      (Polynomial.X^2 - Polynomial.C (7 : ℤ_[3]) : Polynomial ℤ_[3])‖ <
      ‖Polynomial.aeval (1 : ℤ_[3]) (Polynomial.derivative
        (Polynomial.X^2 - Polynomial.C (7 : ℤ_[3]) : Polynomial ℤ_[3]))‖ ^ 2 := by
    rw [hF, hF', h2]
    simpa using h6
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have hz2 : z^2 = 7 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    have h := sub_eq_zero.mp hz
    simpa using h
  refine ⟨z, hz2, ?_⟩
  have h8 : ‖z‖ * ‖z‖ = 1 := by
    rw [← norm_mul, ← sq, hz2]
    exact_mod_cast h7
  nlinarith [norm_nonneg z]

/-- **The class is not empty**: the expansion of a 3-adic square root of 7 is the digit sequence
of an algebraic irrational unit twist. -/
theorem exists_algTwist : ∃ (d : ℕ → Fin 3) (α : ℚ_[3]), d 0 ≠ 0 ∧ IsAlgebraic ℚ α ∧
    (∀ q : ℚ, (q : ℚ_[3]) ≠ α) ∧ IsExpansion d α := by
  obtain ⟨z, hz2, hz1⟩ := exists_sqrt_seven
  obtain ⟨d, hd⟩ := exists_isExpansion z
  have hα2 : (z : ℚ_[3])^2 = 7 := by
    have hz2' : z^2 = ((7:ℕ) : ℤ_[3]) := by rw [hz2]; exact (Nat.cast_ofNat).symm
    have h := congrArg (fun y : ℤ_[3] => (y : ℚ_[3])) hz2'
    simp only [PadicInt.coe_pow, PadicInt.coe_natCast] at h
    exact_mod_cast h
  have hαn : ‖(z : ℚ_[3])‖ = 1 := by rw [← PadicInt.norm_def]; exact hz1
  refine ⟨d, (z : ℚ_[3]), ?_, ?_, ?_, hd⟩
  · intro h0
    have h1 := hd 1
    have h2 : digitsVal d 1 = 0 := by simp [digitsVal, h0]
    rw [h2, Nat.cast_zero, sub_zero, hαn] at h1
    norm_num at h1
  · refine ⟨Polynomial.X^2 - Polynomial.C (7:ℚ),
      Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    simp [hα2]
  · intro q hq
    have hq2 : q^2 = 7 := by
      have h1 : ((q^2 : ℚ) : ℚ_[3]) = ((7 : ℚ) : ℚ_[3]) := by
        push_cast
        rw [hq, hα2]
      exact_mod_cast h1
    have hq2R : (q:ℝ)^2 = 7 := by exact_mod_cast congrArg (fun r : ℚ => (r:ℝ)) hq2
    have h3 := Real.sqrt_sq (abs_nonneg (q:ℝ))
    rw [sq_abs, hq2R] at h3
    have hirr : Irrational (√((7:ℕ):ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
    apply hirr.ne_rat |q|
    push_cast
    exact h3

end NormalNumbers.ConjecturePoolDigits.TwistLongAlg
