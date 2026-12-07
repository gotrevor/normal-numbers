/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutFewCycle
import NormalNumbers.SqrtTwoRoutes.ExponentClosure

/-!
# Few periodic segments of `√2` under an effective dyadic exponent

A `p`-periodic block of the binary digits of `√2` on `[s, s')` shadows a
rational with denominator `(2 ^ p - 1) 2 ^ s` (`RidoutFewCycle.block_close`).  An effective
exponent `λ` at the denominators `(2 ^ p - 1) 2 ^ u` (`ExponentClosure.DyadicExponent`) bounds the
block: `s' ≤ λ s + p` once `s` passes the threshold (`block_exponent`), and Liouville bounds it
below the threshold (`block_small`).  **`rate_of_exponents`**: `Segments` with `r` runs end by
`λ ^ r a + ovh`.

**`bauerBennett_rate`**: the instance `λ = 293/200 = 1.465` from Bauer–Bennett (2002),
Corollary 1.4 with `y = 2` (`SwitchBlock.BauerBennett`, a literature hypothesis `Prop`).  The
corollary allows any fixed positive integer `s` as an extra denominator, with an effectively
computable threshold `q₀(2, s)`, and here `s = 2 ^ p - 1` for the periods `p ≤ P`.
`BauerBennettMersenne P` packages those `P` instances.  Every constant is effective (the
thresholds are effectively computable; they are not stated numerically in the paper).

Compared with Liouville (`FewCycleWindow`, slope `2 ^ r`), the slope is `1.465 ^ r`.
-/

namespace NormalNumbers.SqrtTwoRoutes.EffectiveFewCycle
open DictionaryWindow PeriodicBlocks FewCycleWindow TwoFrequencyDivergence RidoutFewCycle
open ExponentClosure

/-- **Past the threshold**: an effective exponent `λ` bounds a `p`-periodic block of `√2`. -/
theorem block_exponent {l : ℝ} (hl : 1 ≤ l) {p K : ℕ} (hp : 1 ≤ p)
    (lit : DyadicExponent (2 ^ p - 1) K l) {s s' : ℕ} (hs : K ≤ s)
    (hb : PerBlock (Real.sqrt 2) p s s') : (s' : ℝ) ≤ l * s + p := by
  by_contra hcon
  push Not at hcon
  have hsp : s + p ≤ s' := by
    have : ((s + p : ℕ) : ℝ) ≤ s' := by
      push_cast
      have : (0 : ℝ) ≤ s := by positivity
      nlinarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, s' = s + p + k := ⟨s' - (s + p), by omega⟩
  obtain ⟨Z, hclose⟩ := block_close hb
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hq1 : (1 : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 ^ p - 1 by omega)
  have hq0 : (0 : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by linarith
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hlit := lit s hs Z
  have e1 : ((2 ^ p - 1 : ℕ) : ℝ) * (Real.sqrt 2 - Z / (((2 ^ p - 1 : ℕ) : ℝ) * 2 ^ s)) =
      ((2 ^ p - 1 : ℕ) : ℝ) * Real.sqrt 2 - Z / 2 ^ s := by
    field_simp
  have h2 : (2 : ℝ) ^ (-l * (s : ℝ)) <
      |((2 ^ p - 1 : ℕ) : ℝ) * Real.sqrt 2 - Z / 2 ^ s| := by
    rw [← e1, abs_mul, abs_of_pos hq0]
    exact lt_of_lt_of_le hlit (le_mul_of_one_le_left (abs_nonneg _) hq1)
  have key : (2 : ℝ) ^ ((s : ℝ) - l * s) < (2 : ℝ) ^ (-(k : ℝ)) := by
    have a1 : (2 : ℝ) ^ ((s : ℝ) - l * s) = 2 ^ s * (2 : ℝ) ^ (-l * (s : ℝ)) := by
      rw [show (s : ℝ) - l * s = s + (-l * s) by ring, Real.rpow_add (by norm_num),
        Real.rpow_natCast]
    have a2 : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2) ^ k := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
    rw [a1, a2]
    exact lt_trans (mul_lt_mul_of_pos_left h2 h2s) hclose
  have hk := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 key
  push_cast at hcon
  linarith

/-- `√2` satisfies Liouville's bound in the form `FewCycleWindow` uses. -/
theorem sep_sqrt2 : Sep (Real.sqrt 2) (1 / 4) 1 := by
  intro q hq p
  simpa [pow_one, div_eq_mul_inv, mul_comm] using sep_sqrt_two hq p

/-- **Below the threshold**: Liouville bounds a block starting before `K`. -/
theorem block_small {p K s s' : ℕ} (hp : 1 ≤ p) (hs : s < K)
    (hb : PerBlock (Real.sqrt 2) p s s') : s' ≤ 2 * K + 2 * p + 2 := by
  have h := PeriodicBlocks.block_bound (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : 1 ≤ (2 : ℝ) ^ 2 * (1 / 4)) sep_sqrt2 hp hb
  omega

/-- **Few segments at an effective exponent**: with exponents `λ` at every period `p ≤ P`,
`Segments` with `r` runs end by `λ ^ r a + ovh`. -/
theorem rate_of_exponents {l : ℝ} (hl : 1 ≤ l) {P G : ℕ} (K : ℕ → ℕ)
    (lit : ∀ p, 1 ≤ p → p ≤ P → DyadicExponent (2 ^ p - 1) (K p) l) :
    ∃ L : ℕ, ∀ {r a b : ℕ}, Segments (dig (Real.sqrt 2)) P G r a b →
      (b : ℝ) ≤ l ^ r * a + ovh l P G L r := by
  refine ⟨2 * (Finset.range (P + 1)).sup K + 2 * P + 2, fun h => bound_rate hl ?_ h⟩
  intro p hp hpP s s' hb
  have hKle : K p ≤ (Finset.range (P + 1)).sup K :=
    Finset.le_sup (Finset.mem_range.2 (by omega))
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hp0 : (0 : ℝ) ≤ p := by positivity
  by_cases hs : K p ≤ s
  · have := block_exponent hl hp (lit p hp hpP) hs hb
    have : (0 : ℝ) ≤ ((2 * (Finset.range (P + 1)).sup K + 2 * P + 2 : ℕ) : ℝ) := by positivity
    linarith
  · have h := block_small hp (not_le.1 hs) hb
    have h' : s' ≤ 2 * (Finset.range (P + 1)).sup K + 2 * P + 2 := by omega
    have h'' : (s' : ℝ) ≤ ((2 * (Finset.range (P + 1)).sup K + 2 * P + 2 : ℕ) : ℝ) := by
      exact_mod_cast h'
    nlinarith

/-- Bauer–Bennett (2002), Corollary 1.4 with `y = 2`, at the extra denominators `2 ^ p - 1`,
`1 ≤ p ≤ P` (a literature hypothesis; each threshold is effectively computable). -/
def BauerBennettMersenne (P : ℕ) : Prop :=
  ∀ p, 1 ≤ p → p ≤ P → ∃ K, SwitchBlock.BauerBennett (2 ^ p - 1) K

/-- **Slope `1.465 ^ r`** for `Segments` of `√2`, from `BauerBennettMersenne P`. -/
theorem bauerBennett_rate {P : ℕ} (lit : BauerBennettMersenne P) (G : ℕ) :
    ∃ L : ℕ, ∀ {r a b : ℕ}, Segments (dig (Real.sqrt 2)) P G r a b →
      (b : ℝ) ≤ (293 / 200 : ℝ) ^ r * a + ovh (293 / 200) P G L r := by
  have h : ∀ p, ∃ K, 1 ≤ p → p ≤ P → SwitchBlock.BauerBennett (2 ^ p - 1) K := fun p =>
    if hp : 1 ≤ p ∧ p ≤ P then (lit p hp.1 hp.2).imp fun _ hK _ _ => hK
    else ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose K hK using h
  exact rate_of_exponents (by norm_num) K fun p h1 h2 => hK p h1 h2

end NormalNumbers.SqrtTwoRoutes.EffectiveFewCycle
