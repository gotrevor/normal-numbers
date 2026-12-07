/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord
import NormalNumbers.SqrtTwoRoutes.PairWindow

/-!
# The Furstenberg word window `[N, (1 + ε) N + C]`, conditional on Ridout

`FurstenbergWord.sqrtTwo_word_window` puts a binary word `W` in some `3^m √2`, `m ≤ M`, inside
every window `[N, 2N + C]`; the factor `2` comes from the quadratic bound
`sqrtTwo_error_lower`.  This file replaces that Diophantine input by Ridout's theorem and shrinks
the window to `[N, (1 + ε) N + C]` for every `ε > 0`.

* `QuarterReturnRate x κ`: a quarter turn of `H 2^n x` away from the integers within
  `[N, κ N + C]`, for every `H ≥ 1`.  (`κ = 2` is `FurstenbergWord.QuarterReturn`, up to casts.)
* `word_window_rate`: from `QuarterReturnRate x κ`, every window `[N, κ N + C]` holds `W` in some
  `3^m x`, `m ≤ M` (the proof of `FurstenbergWord.word_window`, on `cover_data`).
* `quarterReturnRate_of_ridout`: `RidoutDyadic` gives `QuarterReturnRate x (1 + ε)` for **every**
  algebraic irrational `x`.
* `sqrtTwo_word_window_ridout`: the instance `x = √2`.
* `not_quarterReturnRate_zero`: teeth; the predicate fails at `x = 0` for every `κ`.

**Conditional.**  `PairWindow.RidoutDyadic` is Ridout's p-adic Roth theorem (1957), restricted to
dyadic denominators.  It is a literature input entering as a hypothesis `Prop`, not an axiom; the
theorems here take it as an argument.

Scope.  Like `FurstenbergWord`, this is a corollary of Furstenberg's `×2, ×3` theorem plus a
Diophantine input, about the finite family `3^m x`, `m ≤ M`.  It says nothing about `W` occurring
in `√2` itself.  Different windows may use different `m`, and the constants `C` and `M` are
ineffective (`M` comes from a finite subcover, `C` from Ridout's constant).
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutWindow

open NormalNumbers FurstenbergWord

local notation "𝕋" => UnitAddCircle

/-- Arithmetic input with a real window rate `κ`: for every `H ≥ 1`, `‖H 2^n x‖ ≥ 1/4` for some
`n` in every window `[N, κ N + C]`. -/
def QuarterReturnRate (x : ℝ) (κ : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, (n : ℝ) ≤ κ * N + C ∧
    (1 : ℝ) / 4 ≤ ‖(((H : ℝ) * 2 ^ n * x : ℝ) : 𝕋)‖

/-- **Windowed word occurrence at rate `κ`**: from `QuarterReturnRate x κ`, every window
`[N, κ N + C]` holds `W` in some `3^m x`, `m ≤ M`.  Different windows may use different `m`. -/
theorem word_window_rate {x κ : ℝ} (ret : QuarterReturnRate x κ) (W : List ℕ)
    (hW : ∀ d ∈ W, d < 2) :
    ∃ M C : ℕ, ∀ N : ℕ, ∃ m ≤ M, ∃ n ≥ N, (n : ℝ) ≤ κ * N + C ∧
      OccursAt 2 ((3 : ℝ) ^ m * x) W n := by
  classical
  obtain ⟨H, hH, S, hS⟩ := cover_data W hW
  obtain ⟨C, hC⟩ := ret H hH
  refine ⟨S.sup Prod.snd, C + S.sup Prod.fst, fun N => ?_⟩
  obtain ⟨n, hn, hupper, hb⟩ := hC N
  obtain ⟨⟨i, j⟩, hij, hocc⟩ := hS x n hb
  have hi : (i : ℝ) ≤ (S.sup Prod.fst : ℕ) := by
    exact_mod_cast Finset.le_sup (f := Prod.fst) hij
  refine ⟨j, Finset.le_sup (f := Prod.snd) hij, n + i, by omega, ?_, hocc⟩
  push_cast
  linarith

/-- **Ridout gives rate `1 + ε`**: for every algebraic irrational `x` and `ε > 0`,
`‖H 2^n x‖ ≥ 1/4` for some `n` in every window `[N, (1 + ε) N + C]`.  If the circle norm stayed
below `1/4` on `[N, N + k]`, the error at `N + k` would be `2^k` times the error at `N`, which
Ridout bounds below by `c / 2^(ε N)`. -/
theorem quarterReturnRate_of_ridout (hR : PairWindow.RidoutDyadic) {x : ℝ}
    (halg : IsAlgebraic ℚ x) (hirr : Irrational x) {ε : ℝ} (hε : 0 < ε) :
    QuarterReturnRate x (1 + ε) := by
  intro H hH
  have hy_alg : IsAlgebraic ℚ ((H : ℝ) * x) := (isAlgebraic_natCast (R := ℚ) H).mul halg
  have hy_irr : Irrational ((H : ℝ) * x) := hirr.natCast_mul hH.ne'
  obtain ⟨c, hc, hRc⟩ := hR _ hy_alg hy_irr ε hε
  obtain ⟨C0, hC0⟩ := pow_unbounded_of_one_lt (1 / c) (by norm_num : (1 : ℝ) < 2)
  have hC0' : 1 < (2 : ℝ) ^ C0 * c := by
    rw [div_lt_iff₀ hc] at hC0; linarith
  refine ⟨C0 + 1, fun N => ?_⟩
  by_contra hcon
  push Not at hcon
  have hεN : 0 ≤ ε * N := by positivity
  set k := ⌈ε * N⌉₊ + C0 with hk
  have hceil : (⌈ε * N⌉₊ : ℝ) < ε * N + 1 := Nat.ceil_lt_add_one hεN
  have hsmall : ∀ i ≤ k, ‖(((H : ℝ) * 2 ^ (N + i) * x : ℝ) : 𝕋)‖ < 1 / 4 := by
    intro i hi
    refine hcon (N + i) (by omega) ?_
    have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
    rw [hk] at this
    push_cast at this ⊢
    nlinarith
  have hd := error_doubles (x := x) (H := H) (N := N) k hsmall
  have hlast := hsmall k le_rfl
  rw [norm_coe_eq, hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at hlast
  -- Ridout at `P = round (H 2^N x)`, `u = N`
  set P : ℤ := round ((H : ℝ) * 2 ^ N * x)
  set D : ℝ := |(H : ℝ) * x - P / 2 ^ N|
  have hR1 := hRc P N
  set A : ℝ := (2 : ℝ) ^ (ε * N) with hA
  have hApos : 0 < A := by positivity
  have hsplit : (2 : ℝ) ^ ((1 + ε) * (N : ℝ)) = 2 ^ N * A := by
    rw [add_mul, one_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [hsplit, div_le_iff₀ (by positivity)] at hR1
  have he0 : |(H : ℝ) * 2 ^ N * x - P| = 2 ^ N * D := by
    have : (H : ℝ) * 2 ^ N * x - P = 2 ^ N * ((H : ℝ) * x - P / 2 ^ N) := by
      field_simp
    rw [this, abs_mul, abs_of_pos h2N]
  rw [he0] at hlast
  have hAce : A ≤ (2 : ℝ) ^ ⌈ε * N⌉₊ := by
    rw [hA, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have h2k : (2 : ℝ) ^ k = 2 ^ ⌈ε * N⌉₊ * 2 ^ C0 := by rw [hk, pow_add]
  have hD : 0 ≤ D := abs_nonneg _
  have hC0pos : (0 : ℝ) < 2 ^ C0 := by positivity
  -- `2^k · 2^N D ≥ A · 2^C0 · (2^N D) ≥ 2^C0 c > 1`
  have step1 : A * 2 ^ C0 * (2 ^ N * D) ≤ 2 ^ k * (2 ^ N * D) := by
    rw [h2k]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hAce hC0pos.le
  have step2 : (2 : ℝ) ^ C0 * c ≤ A * 2 ^ C0 * (2 ^ N * D) := by
    have := mul_le_mul_of_nonneg_left hR1 hC0pos.le
    nlinarith
  linarith

/-- **`√2` windowed, conditional on Ridout**: for every `ε > 0` and binary word `W` there are
`M, C` such that every window `[N, (1 + ε) N + C]` holds `W` in some `3^m √2` with `m ≤ M`.
Different windows may use different `m`; `M` and `C` are ineffective. -/
theorem sqrtTwo_word_window_ridout (hR : PairWindow.RidoutDyadic) {ε : ℝ} (hε : 0 < ε)
    (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ M C : ℕ, ∀ N : ℕ, ∃ m ≤ M, ∃ n ≥ N, (n : ℝ) ≤ (1 + ε) * N + C ∧
      OccursAt 2 ((3 : ℝ) ^ m * Real.sqrt 2) W n := by
  have halg : IsAlgebraic ℚ (Real.sqrt 2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, by simp⟩
  exact word_window_rate (quarterReturnRate_of_ridout hR halg irrational_sqrt_two hε) W hW

/-- Teeth: the predicate fails for a rational, e.g. `0`, at every rate `κ`. -/
theorem not_quarterReturnRate_zero (κ : ℝ) : ¬ QuarterReturnRate 0 κ := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos
  obtain ⟨n, -, -, hb⟩ := hC 0
  simp at hb
  linarith

end NormalNumbers.SqrtTwoRoutes.RidoutWindow
