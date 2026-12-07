/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Obstruction O2 refined: a rational family displays every word

Obstruction O2 to the disjunctive-algebraic route asserts a blanket closure: a fixed number
field cannot host a family `f(2^(-L))` that displays every binary word.  It is false as stated, even
over `ℚ`.  For `f(t) = 1 / (1 - 3t)` and fixed `j`, the low `L` bits of `⌊2^(jL) f(2^(-L))⌋` are
exactly `3^j` once `3^(j+1) + 3 < 2^L` (`low_bits_eq_pow_three`), and every positive integer is a
binary prefix of a power of three (`pow_three_binary_prefix`).  So every word is displayed by a
family of rationals (`rational_family_displays`).

The twist example: `√(2t)` takes the rational value `2^(-m)` at `t = 2^(-(2m+1))`
(`sqrt_two_mul_rational_at_odd`), yet `√2 · s` is not in `ℚ(s)` for an indeterminate `s`
(`no_ratfunc_sq_eq_two_mul_X_sq`), so dropping the twist constant `c` in `t = c u^k` can enlarge the
field.

What survives of O2 is the conditional puncture theorem (Siegel), not formalized here.

Stated 2026-11-28.
-/

namespace NormalNumbers.SqrtTwoRoutes.RationalFamily

/-! ### Helpers -/

/-- The integer identity behind `low_bits_eq_pow_three`: with `S = ∑_{i ≤ j} 3^i Q^(j-i)`,
`Q^(j+1) + 3 S = Q S + 3^(j+1)` and `S ≡ 3^j (mod Q)`. -/
theorem low_bits_aux (Q : ℕ) : ∀ j : ℕ, ∃ S : ℕ,
    (Q : ℤ) ^ (j + 1) + 3 * S = Q * S + 3 ^ (j + 1) ∧ S % Q = 3 ^ j % Q
  | 0 => ⟨1, by ring, by simp⟩
  | j + 1 => by
    obtain ⟨S, h1, h2⟩ := low_bits_aux Q j
    refine ⟨Q * S + 3 ^ (j + 1), ?_, ?_⟩
    · push_cast; linear_combination (Q : ℤ) * h1
    · rw [add_comm, Nat.add_mul_mod_self_left]

/-- `q log₂ 3` is never an integer for `q ≥ 1` (`2^p = 3^q` is impossible). -/
theorem logb_three_ne_int (q : ℕ) (hq : 0 < q) (p : ℤ) :
    (q : ℝ) * Real.logb 2 3 ≠ p := by
  intro h
  have h3 : (3 : ℝ) ^ q = 2 ^ (p : ℝ) := by
    rw [← h, ← Real.logb_pow, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hp : 0 ≤ p := by
    have : 0 ≤ (q : ℝ) * Real.logb 2 3 :=
      mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by norm_num))
    rw [h] at this
    exact_mod_cast this
  lift p to ℕ using hp
  rw [Int.cast_natCast, Real.rpow_natCast] at h3
  have h3' : 3 ^ q = 2 ^ p := by exact_mod_cast h3
  have hodd : Odd (3 ^ q) := Odd.pow (by decide)
  rw [h3'] at hodd
  rcases p with _ | p
  · rw [pow_zero] at h3'
    have : 3 ^ q ≥ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hq
    omega
  · exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, by omega⟩)

/-- Some `q log₂ 3 - p`, `q ≥ 1`, lies in `(0, δ)` (Dirichlet, then a sign flip). -/
theorem exists_small_pos (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ p : ℤ, 0 < q ∧ 0 < (q : ℝ) * Real.logb 2 3 - p ∧
      (q : ℝ) * Real.logb 2 3 - p < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : 0 < n := by exact_mod_cast (lt_trans (by positivity) hn : (0 : ℝ) < n)
  obtain ⟨p₀, q₀, hq₀, -, habs⟩ := Real.exists_int_int_abs_mul_sub_le (Real.logb 2 3) hn0
  lift q₀ to ℕ using hq₀.le
  have hq0 : 0 < q₀ := by exact_mod_cast hq₀
  rw [Int.cast_natCast] at habs
  have hsmall : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hδ] at hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hhalf : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    gcongr; linarith
  have hne := logb_three_ne_int q₀ hq0 p₀
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
  · set e := (q₀ : ℝ) * Real.logb 2 3 - p₀ with he
    have ht : 0 < -e := by linarith
    have ht2 : -e ≤ 1 / 2 := by
      have := neg_abs_le e; linarith [abs_neg e ▸ (le_abs_self (-e))]
    set m := ⌊1 / -e⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ ht]; linarith)
    have hmt : (m : ℝ) * -e ≤ 1 := by
      have := Nat.floor_le (a := 1 / -e) (by positivity); rwa [le_div_iff₀ ht] at this
    have hmt' : 1 < ((m : ℝ) + 1) * -e := by
      have := Nat.lt_floor_add_one (1 / -e); rwa [div_lt_iff₀ ht] at this
    have hne' := logb_three_ne_int (m * q₀) (Nat.mul_pos hm1 hq0) (m * p₀ - 1)
    have hval : ((m * q₀ : ℕ) : ℝ) * Real.logb 2 3 - ((m * p₀ - 1 : ℤ) : ℝ) = 1 - m * -e := by
      push_cast; rw [he]; ring
    refine ⟨m * q₀, m * p₀ - 1, Nat.mul_pos hm1 hq0, ?_, ?_⟩
    · rw [hval]
      rcases hmt.lt_or_eq with h | h
      · linarith
      · exfalso; apply hne'; linarith
    · rw [hval]
      linarith [neg_le_abs e, show ((m : ℝ) + 1) * -e = m * -e + -e by ring]
  · exact ⟨q₀, p₀, hq0, hpos, lt_of_le_of_lt ((le_abs_self _).trans habs) hsmall⟩

/-- The low `L` bits of `⌊2^(jL) / (1 - 3 · 2^(-L))⌋` are `3^j`. -/
theorem low_bits_eq_pow_three (j L : ℕ) (hL : 3 ^ (j + 1) + 3 < 2 ^ L) :
    (⌊(2 : ℝ) ^ (j * L) / (1 - 3 / 2 ^ L)⌋).toNat % 2 ^ L = 3 ^ j := by
  obtain ⟨S, h1, h2⟩ := low_bits_aux (2 ^ L) j
  have hLr : (3 : ℝ) ^ (j + 1) + 3 < 2 ^ L := by exact_mod_cast hL
  have hQ : (0 : ℝ) < 2 ^ L - 3 := by
    have := pow_pos (by norm_num : (0 : ℝ) < 3) (j + 1); linarith
  have h1' : ((2 : ℝ) ^ L) ^ (j + 1) + 3 * S = 2 ^ L * S + 3 ^ (j + 1) := by exact_mod_cast h1
  have hx : (2 : ℝ) ^ (j * L) / (1 - 3 / 2 ^ L) = ((2 : ℝ) ^ L) ^ (j + 1) / (2 ^ L - 3) := by
    have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
    have h3 : 1 - 3 / (2 : ℝ) ^ L = (2 ^ L - 3) / 2 ^ L := by rw [sub_div, div_self h2L]
    rw [pow_mul', h3, div_div_eq_mul_div, ← pow_succ]
  have hfl : ⌊(2 : ℝ) ^ (j * L) / (1 - 3 / 2 ^ L)⌋ = (S : ℤ) := by
    rw [hx, Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hQ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (j + 1)]
    · rw [div_lt_iff₀ hQ]
      nlinarith
  rw [hfl, Int.toNat_natCast, h2]
  apply Nat.mod_eq_of_lt
  have : 3 ^ j < 3 ^ (j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- Every positive integer is a binary prefix of some power of three. -/
theorem pow_three_binary_prefix (N : ℕ) (hN : 0 < N) :
    ∃ j k : ℕ, N * 2 ^ k ≤ 3 ^ j ∧ 3 ^ j < (N + 1) * 2 ^ k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ Real.logb 2 N :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  have hab : Real.logb 2 N < Real.logb 2 (N + 1) :=
    Real.logb_lt_logb (by norm_num) hNr (by linarith)
  have hα : 1 ≤ Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q, p, hq, hε0, hεδ⟩ :=
    exists_small_pos (min (Real.logb 2 (N + 1) - Real.logb 2 N) 1) (lt_min (by linarith) one_pos)
  have hmin1 := min_le_left (Real.logb 2 (N + 1) - Real.logb 2 N) 1
  have hmin2 := min_le_right (Real.logb 2 (N + 1) - Real.logb 2 N) 1
  set ε := (q : ℝ) * Real.logb 2 3 - p with hε
  have hp : 0 ≤ p := by
    have : (-1 : ℝ) < p := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have : (-1 : ℤ) < p := by exact_mod_cast this
    omega
  lift p to ℕ using hp
  set m := ⌈Real.logb 2 N / ε⌉₊ with hm
  have hm1 : Real.logb 2 N ≤ m * ε := by
    have := Nat.le_ceil (Real.logb 2 N / ε); rwa [div_le_iff₀ hε0] at this
  have hm2 : (m : ℝ) * ε < Real.logb 2 N + ε := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha hε0.le)) hε0
    rwa [add_mul, div_mul_cancel₀ _ hε0.ne', one_mul] at this
  have hj : Real.logb 2 ((3 : ℝ) ^ (m * q)) = ((m * q : ℕ) : ℝ) * Real.logb 2 3 :=
    Real.logb_pow _ _ _
  have hk : ∀ x : ℝ, 0 < x →
      Real.logb 2 (x * 2 ^ (m * p)) = Real.logb 2 x + ((m * p : ℕ) : ℝ) := by
    intro x hx
    rw [Real.logb_mul hx.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  have hkey : ((m * q : ℕ) : ℝ) * Real.logb 2 3 - ((m * p : ℕ) : ℝ) = m * ε := by
    rw [hε]; push_cast; ring
  refine ⟨m * q, m * p, ?_, ?_⟩
  · have : ((N * 2 ^ (m * p) : ℕ) : ℝ) ≤ ((3 ^ (m * q) : ℕ) : ℝ) := by
      push_cast
      rw [← Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity), hk _ hNr, hj]
      linarith
    exact_mod_cast this
  · have : ((3 ^ (m * q) : ℕ) : ℝ) < (((N + 1) * 2 ^ (m * p) : ℕ) : ℝ) := by
      push_cast
      rw [← Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity),
        hk _ (by positivity), hj]
      linarith
    exact_mod_cast this

/-- **The blanket closure fails over `ℚ`.**  For every binary word `w` there are `j` and `k` such
that, for every large `L`, the top bits of the low `L`-bit window of `⌊2^(jL) f(2^(-L))⌋`,
`f(t) = 1 / (1 - 3t)`, read `1w` (most significant first). -/
theorem rational_family_displays (w : List ℕ) (hw : ∀ b ∈ w, b < 2) :
    ∃ j k : ℕ, ∀ L : ℕ, 3 ^ (j + 1) + 3 < 2 ^ L →
      (⌊(2 : ℝ) ^ (j * L) / (1 - 3 / 2 ^ L)⌋).toNat % 2 ^ L / 2 ^ k =
        Nat.ofDigits 2 (1 :: w).reverse := by
  -- `hw` is not needed: any digit list with top digit `1` gives a positive `N`.
  have hN : 0 < Nat.ofDigits 2 (1 :: w).reverse := by
    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]
    positivity
  obtain ⟨j, k, h1, h2⟩ := pow_three_binary_prefix _ hN
  refine ⟨j, k, fun L hL => ?_⟩
  rw [low_bits_eq_pow_three j L hL]
  exact Nat.div_eq_of_lt_le h1 h2

/-- The twist `√(2t)` is rational at `t = 2^(-(2m+1))`. -/
theorem sqrt_two_mul_rational_at_odd (m : ℕ) :
    Real.sqrt (2 * ((2 : ℝ)⁻¹) ^ (2 * m + 1)) = ((2 : ℝ)⁻¹) ^ m := by
  have h : 2 * ((2 : ℝ)⁻¹) ^ (2 * m + 1) = (((2 : ℝ)⁻¹) ^ m) ^ 2 := by
    rw [← pow_mul, pow_succ]; ring
  rw [h, Real.sqrt_sq (by positivity)]

open Polynomial in
/-- Yet `√2 · s ∉ ℚ(s)`: no rational function squares to `2 s²`. -/
theorem no_ratfunc_sq_eq_two_mul_X_sq : ¬ ∃ f : RatFunc ℚ, f ^ 2 = 2 * RatFunc.X ^ 2 := by
  rintro ⟨f, hf⟩
  have hq : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
    exact f.denom_ne_zero
  have key : f.num ^ 2 = 2 * X ^ 2 * f.denom ^ 2 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [← f.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq)] at hf
    simp only [map_pow, map_mul, map_ofNat, RatFunc.algebraMap_X]
    exact hf
  have hlc := congrArg leadingCoeff key
  have h2 : leadingCoeff (2 : ℚ[X]) = 2 := by
    rw [← C_ofNat]; exact leadingCoeff_C _
  simp only [leadingCoeff_pow, leadingCoeff_mul, (RatFunc.monic_denom f).leadingCoeff,
    leadingCoeff_X, h2, one_pow, mul_one] at hlc
  apply irrational_sqrt_two
  refine ⟨|f.num.leadingCoeff|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hlc

/-! ## The puncture theorem (frozen)

What survives of O2 is the classification of plane curves with `K`-points over infinitely many
dyadic fibres.  Statement only.  The paper
deduction is from Siegel's theorem; a conditional proof from Siegel's theorem is not formalized
here. -/

open Polynomial in
/-- Evaluate a plane polynomial `P(T, Y)` at `(t, y)`: the first argument specializes `T`. -/
noncomputable def planeEval {K E : Type*} [Field K] [Field E] [Algebra K E]
    (P : Polynomial (Polynomial K)) (t y : E) : E :=
  P.eval₂ (eval₂RingHom (algebraMap K E) t) y

/-- **Frozen.**  Number-field points on infinitely many dyadic fibres of an irreducible
plane curve force a birational monomial parametrization `t = c U^k` of its `T`-coordinate. -/
def DyadicPunctureClassification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : Polynomial (Polynomial K)),
    Irreducible P → 0 < P.natDegree →
    Set.Infinite {n : ℕ | ∃ y : K, planeEval P ((2 : K) ^ n)⁻¹ y = 0} →
    ∃ (c : K) (k : ℕ) (y : RatFunc K), c ≠ 0 ∧ 0 < k ∧
      let t : RatFunc K := algebraMap K (RatFunc K) c * RatFunc.X ^ k
      planeEval P t y = 0 ∧
        RatFunc.X ∈ IntermediateField.adjoin K ({t, y} : Set (RatFunc K))

end NormalNumbers.SqrtTwoRoutes.RationalFamily
