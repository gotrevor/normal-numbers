/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunLines
import NormalNumbers.SqrtTwoRoutes.RidoutLines

/-!
# Charging long bad runs to the cofactor line count

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts") and `RunLines`.

* `CofactorLines ε η N` and the literature `Prop` `BugeaudEvertseCofactor`
  (`∀ ε > 0, 0 < η < 1, CofactorLines ε η (beCount ε)`): Bugeaud-Evertse, Acta Arith. 133
  (2008), Corollary 5.2 with (5.10)-(5.13), checked against the printed statement
  (pp. 8-9): `S₁ = ∅`,
  `S₂ = {2}`, `f_∞ = 1 + η + ε`, `f_2 = 1 - η` (so `f_p ≥ 0`, `Σ f_p = 2 + ε`), `d = 2`,
  `ξ = 1/√2`.  For `y = q 2^u` with `q ≤ y^η`, `|y|_2 ≤ 2^-u = q/y ≤ y^-(1-η)`, so every such
  approximant is a solution of (5.11); (5.13) at `d = 2` is `beCount ε`, with NO factor for the
  number of cofactors and no dependence on `η`.  The paper's threshold
  `y > max(2H(ξ), 2^(4/ε))` uses the ABSOLUTE multiplicative height (normalisation (4.1),
  `d(v) = [K_v : Q_p]/[K : Q]`), so `H(1/√2) = M(2X² - 1)^(1/2) = √2` and `2H = 2√2`;
  the `Prop` asks only `y > 8` and
  `y > 2^(4/ε)`, a SUBSET of the paper's solutions, so it is implied by the corollary (the
  height value is not proved here).  This is a different specialisation from
  `RidoutLines.BugeaudEvertseLines` (`y = 2^u` only).
* `charge`: an entry witness `(q₀, p₀)` at `u₀` sharing its value with a witness at `u₁` is a
  solution once `Q ≤ (2^u₀)^η` and `Q β (Q 2^u₀)^(η+ε) ≤ 2^(u₁ - u₀)` (and the thresholds):
  `RunLines.entry_residual` gives `|ξ - p₀/y₀| y₀ ≤ Q β 2^-(u₁ - u₀)`.
* **`long_runs_le`**: any family of long runs (entry and terminal witnesses of one value, each
  pair of entries separated by a good index) has at most `beCount ε` members.
* `logfree`, **`long_runs_le_logfree`**: with `Q ≤ 2^e`,
  `e ≤ η u₀` and `3Qβ < 1`, a run of length `L = u₁ - u₀ ≥ (η + ε)(u₀ + e)` is long; no `log Q`
  prefactor (`Q β < 1`).

**CONDITIONAL on `BugeaudEvertseCofactor`** (literature `Prop`).  Only runs of relative length
about `(η + ε)(u₀ + log₂ Q) + log₂(Qβ)` are charged; shorter runs are free and uncounted.
-/

namespace NormalNumbers.SqrtTwoRoutes.CofactorCharge

open Finset RunLines

/-- The cofactor line count at a fixed bound `N`, for `ξ = 1/√2`. -/
def CofactorLines (ε η : ℝ) (N : ℕ) : Prop :=
  ∀ S : Finset (ℤ × ℕ × ℕ),
    (∀ s ∈ S, 1 ≤ s.2.1 ∧ (8 : ℝ) < s.2.1 * 2 ^ s.2.2 ∧
      (2 : ℝ) ^ (4 / ε) < s.2.1 * 2 ^ s.2.2 ∧
      (s.2.1 : ℝ) ≤ ((s.2.1 : ℝ) * 2 ^ s.2.2) ^ η ∧
      |1 / √2 - s.1 / ((s.2.1 : ℝ) * 2 ^ s.2.2)| * ((s.2.1 : ℝ) * 2 ^ s.2.2) ^ (1 + η + ε) ≤ 1) →
    (S.image fun s => (s.1 : ℝ) / ((s.2.1 : ℝ) * 2 ^ s.2.2)).card ≤ N

/-- **Bugeaud-Evertse Corollary 5.2 with an odd cofactor** (literature `Prop`, not proved). -/
def BugeaudEvertseCofactor : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → η < 1 → CofactorLines ε η (RidoutLines.beCount ε)

/-- The entry witness of a long run is a solution of the cofactor system. -/
theorem charge {β ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {Q u₀ u₁ q₀ q₁ : ℕ} {p₀ p₁ : ℤ}
    (h₀ : Wit (1 / √2) β Q u₀ q₀ p₀) (h₁ : Wit (1 / √2) β Q u₁ q₁ p₁)
    (hv : val u₀ q₀ p₀ = val u₁ q₁ p₁) (hu : u₀ ≤ u₁)
    (hQ : (Q : ℝ) ≤ ((2 : ℝ) ^ u₀) ^ η)
    (hL : Q * β * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) ≤ 2 ^ (u₁ - u₀))
    (ht1 : (8 : ℝ) < 2 ^ u₀) (ht2 : (2 : ℝ) ^ (4 / ε) < 2 ^ u₀) :
    1 ≤ q₀ ∧ (8 : ℝ) < q₀ * 2 ^ u₀ ∧ (2 : ℝ) ^ (4 / ε) < q₀ * 2 ^ u₀ ∧
      (q₀ : ℝ) ≤ ((q₀ : ℝ) * 2 ^ u₀) ^ η ∧
      |1 / √2 - p₀ / ((q₀ : ℝ) * 2 ^ u₀)| * ((q₀ : ℝ) * 2 ^ u₀) ^ (1 + η + ε) ≤ 1 := by
  have hres := entry_residual h₀ h₁ hv hu
  obtain ⟨hq1, hqQ, -⟩ := h₀
  have hq1R : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq1
  have hqQR : (q₀ : ℝ) ≤ Q := by exact_mod_cast hqQ
  have h2u : (0 : ℝ) < 2 ^ u₀ := by positivity
  set y : ℝ := (q₀ : ℝ) * 2 ^ u₀ with hy
  have hy0 : 0 < y := by positivity
  have hyu : (2 : ℝ) ^ u₀ ≤ y := by rw [hy]; nlinarith
  have hyQ : y ≤ (Q : ℝ) * 2 ^ u₀ := by rw [hy]; exact mul_le_mul_of_nonneg_right hqQR h2u.le
  refine ⟨hq1, by linarith, by linarith, ?_, ?_⟩
  · calc (q₀ : ℝ) ≤ Q := hqQR
      _ ≤ ((2 : ℝ) ^ u₀) ^ η := hQ
      _ ≤ y ^ η := Real.rpow_le_rpow h2u.le hyu hη.le
  · -- |ξ - p/y| = res / y, and y^(1+η+ε) = y * y^(η+ε)
    have hsplit : |1 / √2 - p₀ / y| = |y * (1 / √2) - p₀| / y := by
      rw [show y * (1 / √2) - p₀ = y * (1 / √2 - p₀ / y) by field_simp, abs_mul,
        abs_of_pos hy0]
      field_simp
    have hpow : y ^ (1 + η + ε) = y * y ^ (η + ε) := by
      rw [show (1 : ℝ) + η + ε = 1 + (η + ε) by ring, Real.rpow_add hy0, Real.rpow_one]
    have hres' : |y * (1 / √2) - p₀| ≤ Q * β / 2 ^ (u₁ - u₀) := hres
    have hmono : y ^ (η + ε) ≤ ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) :=
      Real.rpow_le_rpow hy0.le hyQ (by linarith)
    have h2L : (0 : ℝ) < 2 ^ (u₁ - u₀) := by positivity
    have hcanc : |y * (1 / √2) - p₀| / y * (y * y ^ (η + ε)) =
        |y * (1 / √2) - p₀| * y ^ (η + ε) := by
      field_simp
    rw [hsplit, hpow, hcanc]
    have hnn : 0 ≤ y ^ (η + ε) := by positivity
    calc |y * (1 / √2) - p₀| * y ^ (η + ε) ≤ (Q * β / 2 ^ (u₁ - u₀)) * y ^ (η + ε) :=
          mul_le_mul_of_nonneg_right hres' hnn
      _ ≤ (Q * β / 2 ^ (u₁ - u₀)) * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) := by
          apply mul_le_mul_of_nonneg_left hmono
          have : 0 ≤ (Q : ℝ) * β := by
            have := abs_nonneg (y * (1 / √2) - p₀)
            have := hres'.trans' this
            rw [le_div_iff₀ h2L] at this; linarith
          positivity
      _ = Q * β * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) / 2 ^ (u₁ - u₀) := by ring
      _ ≤ 1 := by rw [div_le_one h2L]; exact hL

/-- **At most `beCount ε` long runs**: a family of long runs whose entries are pairwise
separated by a good index. -/
theorem long_runs_le (hBE : BugeaudEvertseCofactor) {β ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη1 : η < 1) {Q : ℕ} {ι : Type*} (I : Finset ι) (u₀ u₁ q₀ q₁ : ι → ℕ) (p₀ p₁ : ι → ℤ)
    (h₀ : ∀ i ∈ I, Wit (1 / √2) β Q (u₀ i) (q₀ i) (p₀ i))
    (h₁ : ∀ i ∈ I, Wit (1 / √2) β Q (u₁ i) (q₁ i) (p₁ i))
    (hv : ∀ i ∈ I, val (u₀ i) (q₀ i) (p₀ i) = val (u₁ i) (q₁ i) (p₁ i))
    (hu : ∀ i ∈ I, u₀ i ≤ u₁ i)
    (hQ : ∀ i ∈ I, (Q : ℝ) ≤ ((2 : ℝ) ^ u₀ i) ^ η)
    (hL : ∀ i ∈ I, Q * β * ((Q : ℝ) * 2 ^ u₀ i) ^ (η + ε) ≤ 2 ^ (u₁ i - u₀ i))
    (ht1 : ∀ i ∈ I, (8 : ℝ) < 2 ^ u₀ i) (ht2 : ∀ i ∈ I, (2 : ℝ) ^ (4 / ε) < 2 ^ u₀ i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, u₀ i < u₀ j →
      ∃ g, u₀ i ≤ g ∧ g ≤ u₀ j ∧ ∀ q p, ¬ Wit (1 / √2) β Q g q p)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, u₀ i = u₀ j → i = j) :
    I.card ≤ RidoutLines.beCount ε := by
  classical
  set trip : ι → ℤ × ℕ × ℕ := fun i => (p₀ i, q₀ i, u₀ i)
  have hS := hBE ε η hε hη hη1 (I.image trip) (fun s hs => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact charge hε hη (h₀ i hi) (h₁ i hi) (hv i hi) (hu i hi) (hQ i hi) (hL i hi)
      (ht1 i hi) (ht2 i hi))
  rw [Finset.image_image] at hS
  have hvinj : Set.InjOn ((fun s : ℤ × ℕ × ℕ => (s.1 : ℝ) / ((s.2.1 : ℝ) * 2 ^ s.2.2)) ∘ trip)
      I := by
    intro i hi j hj hij
    simp only [Function.comp, trip] at hij
    have hval : val (u₀ i) (q₀ i) (p₀ i) = val (u₀ j) (q₀ j) (p₀ j) := hij
    by_contra hne
    rcases lt_trichotomy (u₀ i) (u₀ j) with hlt | heq | hgt
    · obtain ⟨g, hg1, hg2, hgood⟩ := hsep i hi j hj hlt
      exact runs_distinct (h₀ i hi) (h₀ j hj) hg1 hg2 hgood hval
    · exact hne (hinj i hi j hj heq)
    · obtain ⟨g, hg1, hg2, hgood⟩ := hsep j hj i hi hgt
      exact runs_distinct (h₀ j hj) (h₀ i hi) hg1 hg2 hgood hval.symm
  rwa [Finset.card_image_of_injOn hvinj] at hS

/-- The log-free duration: `Q ≤ 2^e`, `e ≤ η u₀`, `3Qβ < 1`, and
`L = u₁ - u₀ ≥ (η + ε)(u₀ + e)` give both charging hypotheses, with no `log Q` prefactor. -/
theorem logfree {β ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {Q u₀ u₁ e : ℕ}
    (hβ : 3 * Q * β < 1) (hQe : Q ≤ 2 ^ e) (he : (e : ℝ) ≤ η * u₀)
    (hL : (η + ε) * ((u₀ : ℝ) + e) ≤ (u₁ - u₀ : ℕ)) :
    (Q : ℝ) ≤ ((2 : ℝ) ^ u₀) ^ η ∧ Q * β * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) ≤ 2 ^ (u₁ - u₀) := by
  have hQR : (Q : ℝ) ≤ 2 ^ e := by exact_mod_cast hQe
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  constructor
  · calc (Q : ℝ) ≤ 2 ^ e := hQR
      _ = (2 : ℝ) ^ (e : ℝ) := (Real.rpow_natCast 2 e).symm
      _ ≤ (2 : ℝ) ^ (η * u₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = ((2 : ℝ) ^ u₀) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  · have hQβ : (Q : ℝ) * β ≤ 1 := by nlinarith
    have hbase : (Q : ℝ) * 2 ^ u₀ ≤ (2 : ℝ) ^ ((u₀ : ℝ) + e) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_left hQR (by positivity)
    have hpow : ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) ≤ (2 : ℝ) ^ ((η + ε) * ((u₀ : ℝ) + e)) := by
      rw [mul_comm (η + ε), Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have hfin : (2 : ℝ) ^ ((η + ε) * ((u₀ : ℝ) + e)) ≤ 2 ^ (u₁ - u₀) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
    have hnn : 0 ≤ ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) := by positivity
    calc (Q : ℝ) * β * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) ≤ 1 * ((Q : ℝ) * 2 ^ u₀) ^ (η + ε) :=
          mul_le_mul_of_nonneg_right hQβ hnn
      _ ≤ 2 ^ (u₁ - u₀) := by rw [one_mul]; exact hpow.trans hfin

/-- **Finite count of long runs, log-free form**: runs of length `≥ (η + ε)(u₀ + e)`, entries
pairwise separated by a good index, past the cutoffs, number at most `beCount ε`. -/
theorem long_runs_le_logfree (hBE : BugeaudEvertseCofactor) {β ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hη1 : η < 1) {Q e : ℕ} (hβ : 3 * Q * β < 1) (hQe : Q ≤ 2 ^ e)
    {ι : Type*} (I : Finset ι) (u₀ u₁ q₀ q₁ : ι → ℕ) (p₀ p₁ : ι → ℤ)
    (h₀ : ∀ i ∈ I, Wit (1 / √2) β Q (u₀ i) (q₀ i) (p₀ i))
    (h₁ : ∀ i ∈ I, Wit (1 / √2) β Q (u₁ i) (q₁ i) (p₁ i))
    (hv : ∀ i ∈ I, val (u₀ i) (q₀ i) (p₀ i) = val (u₁ i) (q₁ i) (p₁ i))
    (hu : ∀ i ∈ I, u₀ i ≤ u₁ i)
    (he : ∀ i ∈ I, (e : ℝ) ≤ η * u₀ i)
    (hL : ∀ i ∈ I, (η + ε) * ((u₀ i : ℝ) + e) ≤ (u₁ i - u₀ i : ℕ))
    (ht1 : ∀ i ∈ I, (8 : ℝ) < 2 ^ u₀ i) (ht2 : ∀ i ∈ I, (2 : ℝ) ^ (4 / ε) < 2 ^ u₀ i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, u₀ i < u₀ j →
      ∃ g, u₀ i ≤ g ∧ g ≤ u₀ j ∧ ∀ q p, ¬ Wit (1 / √2) β Q g q p)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, u₀ i = u₀ j → i = j) :
    I.card ≤ RidoutLines.beCount ε :=
  long_runs_le hBE hε hη hη1 I u₀ u₁ q₀ q₁ p₀ p₁ h₀ h₁ hv hu
    (fun i hi => (logfree hε hη hβ hQe (he i hi) (hL i hi)).1)
    (fun i hi => (logfree hε hη hβ hQe (he i hi) (hL i hi)).2) ht1 ht2 hsep hinj

end NormalNumbers.SqrtTwoRoutes.CofactorCharge
