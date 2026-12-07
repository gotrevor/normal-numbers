/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairHeightNorm

/-!
# A diagonal pair family: `α + β ≥ 5`, so the pair needs slope `≥ 2` at `β = 3`

Read `PairHeight.lean` and `PairHeightNorm.lean`.  The family and its identity
`9q⁴ P(1/q + 1/(3q²)) = 1` were found by imposing the numerator `+1` at the third approximant.
The digit shadow, the quadratic facts and the obstructions are in Lean.

* `shadow_gap` (general): if `x = 1/2^N + 1/(3 · 2^I) + δ` with `N < I`, `0 ≤ δ` and
  `δ 2^E < 1/12`, then neither `x` nor `3x` has `11` at a start `j` with `N ≤ j` and `j + 2 ≤ E`.
  So `x` is the `1/3` pattern after `I`, and `3x` has one `1` at `I − 1`.
* `xg N`, the positive root of `P(X) = (1 − 6q)X² + (9 − 9q)X + 9` with `q = 2^N`.  `xg_facts`:
  `x = z + δ` with `z = 1/q + 1/(3q²)` and `0 < δ < 1/(36 q⁵)`.  `P(z) = 1/(9q⁴)`, and
  `P(z) − P(x)` factors with the second factor `≥ 9(q − 1)`.
* **`diag_gap`**: for `N ≥ 3`, no pair hit at a start `j ∈ [N, 5N − 1)`.
* `xg_root`, `xg_height`, `xg_irrational`: `3x` is a root of
  `(1 − 6q)Y² + (27 − 27q)Y + 81`, with coefficients `≤ 2^(N+5)`.  It is irrational because
  `(9q + 3)² < (9q + 3)² + 36 < (9q + 4)²`.
* **`slope_plus_height_five`**: `Uniform Hit α β γ` forces `α + β ≥ 5`.
* **`slope_at_three`**: so `Uniform Hit α 3 γ` forces `α ≥ 2`.
* `slope_ge_one`: any uniform window at all forces `α ≥ 1`.

**The pair frontier at `β = 3`.**  The infimum of admissible slopes lies in `[2, 3]`.  The upper
end is `PairHeightNorm.pair_uniform_three`; whether it is attained is OPEN.  On the diagonal
`log₂ H ≈ N` this family matches the joint-norm upper bound `max (3N + 2 log₂ H, 2N + 3 log₂ H)`
up to a constant.  It does not determine the whole frontier.

Numerical control (`experiments/pair_height/diag.py`, exact isqrt, `N ∈ {3, …, 16}`): for `N ≥ 4`
the first pair hit at a start `≥ N` is exactly `5N + 3`, four past the proved end.  `5x` hits at
`2N − 1`.

**Weight.**  A matching lower family on the diagonal.  The quadratic varies with `N`; `√2` alone
stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairDiagonal

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin PairSqrtCount PairHeight HeightMenu

/-- **The shadow gap** for `x = 1/2^N + 1/(3 · 2^I) + δ`. -/
theorem shadow_gap {x δ : ℝ} {N I E : ℕ} (hNI : N + 1 ≤ I)
    (hx : x = 1 / 2 ^ N + 1 / (3 * 2 ^ I) + δ) (δ0 : 0 ≤ δ) (hδ : δ * 2 ^ E < 1 / 12)
    (j : ℕ) (h1 : N ≤ j) (h2 : j + 2 ≤ E) : ¬Hit x j := by
  have sm : ∀ k, k ≤ E → δ * 2 ^ k < 1 / 12 := fun k hk => by
    have : (2 : ℝ) ^ k ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) hk
    nlinarith
  have pdivM : ∀ M k, M ≤ k → ((2 ^ (k - M) : ℕ) : ℝ) / 2 ^ k = 1 / 2 ^ M := fun M k hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show M + d - M = d by omega]; push_cast; rw [pow_add]; field_simp
  have pdiv : ∀ k, N ≤ k → ((2 ^ (k - N) : ℕ) : ℝ) / 2 ^ k = 1 / 2 ^ N := pdivM N
  -- `x` is zero on `[N, I)`
  have xlow : ∀ k, N ≤ k → k + 1 ≤ I → k + 1 ≤ E → dg x k = 0 := by
    intro k hk1 hk2 hk3
    refine dz (K := 2 ^ (k - N)) (e := 1 / (3 * 2 ^ I) + δ) ?_ (by positivity) ?_
    · rw [pdiv k hk1, hx]; ring
    · have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) hk2
      have : 1 / (3 * (2 : ℝ) ^ I) * 2 ^ (k + 1) ≤ 1 / 3 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := sm (k + 1) hk3
      rw [add_mul]; linarith
  -- `x` is zero at even offsets `I + 2m`
  have xeven : ∀ m, I + 2 * m + 1 ≤ E → dg x (I + 2 * m) = 0 := by
    intro m hm
    obtain ⟨k, hk⟩ := four_pow m
    refine dz (K := 2 ^ (I + 2 * m - N) + k) (e := 1 / (3 * 2 ^ (I + 2 * m)) + δ) ?_
      (by positivity) ?_
    · have e2 : (1 : ℝ) / (3 * 2 ^ I) = k / 2 ^ (I + 2 * m) + 1 / (3 * 2 ^ (I + 2 * m)) := by
        have hj : (2 : ℝ) ^ (I + 2 * m) = 2 ^ I * 4 ^ m := by rw [pow_add, pow_mul]; norm_num
        have hk' : (4 : ℝ) ^ m = 3 * k + 1 := by exact_mod_cast hk
        rw [hj, hk']; field_simp
      rw [Nat.cast_add, add_div, pdiv _ (by omega), hx, e2]; ring
    · have : 1 / (3 * (2 : ℝ) ^ (I + 2 * m)) * 2 ^ (I + 2 * m + 1) = 2 / 3 := by
        rw [pow_succ]; field_simp
      have := sm (I + 2 * m + 1) hm
      rw [add_mul]; linarith
  -- `3x` is zero on `[N, I − 1)` and on `[I, E)`
  have ylow : ∀ k, N ≤ k → k + 2 ≤ I → k + 1 ≤ E → dg (3 * x) k = 0 := by
    intro k hk1 hk2 hk3
    refine dz (K := 3 * 2 ^ (k - N)) (e := 1 / 2 ^ I + 3 * δ) ?_ (by positivity) ?_
    · rw [Nat.cast_mul, mul_div_assoc, pdiv k hk1, hx]; field_simp; ring
    · have : (2 : ℝ) ^ (k + 1) * 2 ≤ 2 ^ I := by
        calc (2 : ℝ) ^ (k + 1) * 2 = 2 ^ (k + 2) := by ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk2
      have : 1 / (2 : ℝ) ^ I * 2 ^ (k + 1) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := sm (k + 1) hk3
      have e : (1 / (2 : ℝ) ^ I + 3 * δ) * 2 ^ (k + 1) =
          1 / (2 : ℝ) ^ I * 2 ^ (k + 1) + 3 * (δ * 2 ^ (k + 1)) := by ring
      rw [e]; linarith
  have yhigh : ∀ k, I ≤ k → k + 1 ≤ E → dg (3 * x) k = 0 := by
    intro k hk1 hk3
    refine dz (K := 3 * 2 ^ (k - N) + 2 ^ (k - I)) (e := 3 * δ) ?_ (by positivity) ?_
    · rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc, pdiv k (by omega), pdivM I k hk1, hx]
      field_simp; ring
    · have := sm (k + 1) hk3
      rw [mul_assoc]; linarith
  have hxj : dg x j = 0 ∨ dg x (j + 1) = 0 := by
    by_cases hi : j + 1 ≤ I
    · exact Or.inl (xlow j h1 hi (by omega))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show I ≤ j by omega)
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        have := xeven m (by omega)
        rwa [show I + 2 * m = j by omega] at this
      · right
        have := xeven (m + 1) (by omega)
        rwa [show I + 2 * (m + 1) = j + 1 by omega] at this
  have hyj : dg (3 * x) j = 0 ∨ dg (3 * x) (j + 1) = 0 := by
    by_cases hi : j + 2 ≤ I
    · exact Or.inl (ylow j h1 hi (by omega))
    · by_cases hi' : j + 1 = I
      · exact Or.inr (yhigh (j + 1) (by omega) (by omega))
      · exact Or.inl (yhigh j (by omega) (by omega))
  unfold Hit
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · rcases hxj with h | h <;> omega
  · rcases hyj with h | h <;> omega

/-! ## The diagonal family -/

/-- The positive root of `(1 − 6q)X² + (9 − 9q)X + 9`, `q = 2^N`. -/
noncomputable def xg (N : ℕ) : ℝ :=
  (Real.sqrt ((9 * 2 ^ N + 3) ^ 2 + 36) - 9 * (2 ^ N - 1)) / (2 * (6 * 2 ^ N - 1))

theorem xg_facts {N : ℕ} (hN : 1 ≤ N) :
    (1 - 6 * 2 ^ N) * xg N ^ 2 + (9 - 9 * 2 ^ N) * xg N + 9 = 0 ∧
    0 ≤ xg N - (1 / 2 ^ N + 1 / (3 * (2 ^ N) ^ 2)) ∧
    (xg N - (1 / 2 ^ N + 1 / (3 * (2 ^ N) ^ 2))) * (36 * (2 ^ N) ^ 5) < 1 := by
  set q : ℝ := 2 ^ N with hqdef
  have hq : 2 ≤ q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hdef : xg N = (Real.sqrt ((9 * q + 3) ^ 2 + 36) - 9 * (q - 1)) / (2 * (6 * q - 1)) := rfl
  have hD : 0 ≤ (9 * q + 3) ^ 2 + 36 := by positivity
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg ((9 * q + 3) ^ 2 + 36)
  have hgt : 9 * q + 3 < Real.sqrt ((9 * q + 3) ^ 2 + 36) := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have den : 0 < 2 * (6 * q - 1) := by linarith
  have hX : xg N * (2 * (6 * q - 1)) = Real.sqrt ((9 * q + 3) ^ 2 + 36) - 9 * (q - 1) := by
    rw [hdef]; exact div_mul_cancel₀ _ den.ne'
  have hs' : (2 * (6 * q - 1) * xg N + 9 * (q - 1)) ^ 2 = (9 * q + 3) ^ 2 + 36 := by
    rw [show 2 * (6 * q - 1) * xg N + 9 * (q - 1) = Real.sqrt ((9 * q + 3) ^ 2 + 36) by
      linarith [hX]]
    exact hs
  have root : (1 - 6 * q) * xg N ^ 2 + (9 - 9 * q) * xg N + 9 = 0 := by
    have : (6 * q - 1) * ((1 - 6 * q) * xg N ^ 2 + (9 - 9 * q) * xg N + 9) = 0 := by
      linear_combination (-1 / 4 : ℝ) * hs'
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have xpos : 0 < xg N := by rw [hdef]; apply div_pos _ den; linarith
  set z : ℝ := 1 / q + 1 / (3 * q ^ 2)
  have z0 : 0 < z := by positivity
  have Pz : (1 - 6 * q) * z ^ 2 + (9 - 9 * q) * z + 9 = 1 / (9 * q ^ 4) := by
    simp only [z]; field_simp; ring
  -- `P(z) − P(x) = (z − x)((1 − 6q)(z + x) + 9 − 9q)`, second factor `≤ −9(q − 1)`
  have fac : 1 / (9 * q ^ 4) = (xg N - z) * ((6 * q - 1) * (z + xg N) + 9 * (q - 1)) := by
    rw [← Pz]; linear_combination root
  have F : 0 < (6 * q - 1) * (z + xg N) + 9 * (q - 1) := by nlinarith
  have δ0 : 0 < xg N - z := by
    have : 0 < 1 / (9 * q ^ 4) := by positivity
    rw [fac] at this
    exact pos_of_mul_pos_left this F.le
  refine ⟨root, δ0.le, ?_⟩
  -- `δ = 1/(9q⁴ F)` with `F > 9(q − 1) ≥ 9q/2` when `q ≥ 2`; for `q = 1` use `F > 5(z + x)`
  have hF : 4 * q < (6 * q - 1) * (z + xg N) + 9 * (q - 1) := by
    have : 0 < (6 * q - 1) * (z + xg N) := by apply mul_pos <;> linarith
    linarith
  have q4 : 0 < 9 * q ^ 4 := by positivity
  have e : xg N - z = 1 / (9 * q ^ 4) / ((6 * q - 1) * (z + xg N) + 9 * (q - 1)) := by
    rw [fac]; field_simp
  rw [e, div_div, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  nlinarith [mul_pos q4 (sub_pos.2 hF)]

/-- **The diagonal gap**: no pair hit at a start `j ∈ [N, 5N − 1)`. -/
theorem diag_gap {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (h1 : N ≤ j) (h2 : j + 2 ≤ 5 * N) :
    ¬Hit (xg N) j := by
  obtain ⟨_, d0, d1⟩ := xg_facts hN
  refine shadow_gap (I := 2 * N) (E := 5 * N) (δ := xg N - (1 / 2 ^ N + 1 / (3 * (2 ^ N) ^ 2)))
    (by omega) ?_ d0 ?_ j h1 h2
  · rw [show (2 : ℝ) ^ (2 * N) = (2 ^ N) ^ 2 by ring]; ring
  · have e : (2 : ℝ) ^ (5 * N) = (2 ^ N) ^ 5 := by ring
    rw [e]
    have : 0 ≤ (xg N - (1 / 2 ^ N + 1 / (3 * (2 ^ N) ^ 2))) * (2 ^ N) ^ 5 := by positivity
    nlinarith

/-- The height bound `2^(N+5)`. -/
def hg (N : ℕ) : ℕ := 2 ^ (N + 5)

theorem log_hg (N : ℕ) : Nat.log 2 (hg N) = N + 5 := Nat.log_pow (by norm_num) _

/-- `3x` is a root of `(1 − 6q)Y² + (27 − 27q)Y + 81`. -/
theorem xg_root {N : ℕ} (hN : 1 ≤ N) :
    (((1 - 6 * 2 ^ N : ℤ)) : ℝ) * (3 * xg N) ^ 2 + (((27 - 27 * 2 ^ N : ℤ)) : ℝ) * (3 * xg N) +
      ((81 : ℤ) : ℝ) = 0 := by
  have r := (xg_facts hN).1
  push_cast
  linear_combination 9 * r

theorem xg_height {N : ℕ} (hN : 2 ≤ N) :
    |(((1 - 6 * 2 ^ N : ℤ)) : ℝ)| ≤ (hg N : ℝ) ∧ |(((27 - 27 * 2 ^ N : ℤ)) : ℝ)| ≤ (hg N : ℝ) ∧
    |((81 : ℤ) : ℝ)| ≤ (hg N : ℝ) := by
  have e : ((hg N : ℕ) : ℝ) = 32 * 2 ^ N := by unfold hg; push_cast; rw [pow_add]; norm_num; ring
  have h4 : (4 : ℝ) ≤ 2 ^ N := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
  rw [e]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_of_pos (by norm_num)]; linarith

theorem xg_irrational {N : ℕ} (hN : 1 ≤ N) : Irrational (3 * xg N) := by
  set S : ℕ := 9 * 2 ^ N + 3 with hS
  have hsq : ¬IsSquare (S ^ 2 + 36) := by
    rintro ⟨r, hr⟩
    have h21 : 21 ≤ S := by
      have : 2 ≤ 2 ^ N := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
      omega
    have lo : S < r := by
      by_contra h; push Not at h
      have := Nat.mul_le_mul h h
      have : S ^ 2 = S * S := by ring
      omega
    have hi : r < S + 1 := by
      by_contra h; push Not at h
      have := Nat.mul_le_mul h h
      have : (S + 1) * (S + 1) = S ^ 2 + 2 * S + 1 := by ring
      omega
    omega
  have hs : Irrational (Real.sqrt ((S ^ 2 + 36 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr hsq
  have hx : Irrational (xg N) := by
    have h6 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have := ((hs.sub_natCast (9 * (2 ^ N - 1))).div_natCast (m := 2 * (6 * 2 ^ N - 1))
      (by omega))
    rw [hS] at this
    push_cast [Nat.cast_sub h6, Nat.cast_sub (show 1 ≤ 6 * 2 ^ N by omega)] at this
    unfold xg; exact this
  have := hx.natCast_mul (m := 3) (by norm_num)
  push_cast at this
  exact this

/-- **`α + β ≥ 5`** for every uniform pair window. -/
theorem slope_plus_height_five {α β γ : ℝ} (hU : Uniform Hit α β γ) : 5 ≤ α + β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((5 * |β| + |γ| + 1) / (5 - (α + β)))
  have hN : 2 ≤ n + 2 := by omega
  obtain ⟨ha, hb, hc⟩ := xg_height hN
  obtain ⟨i, h1, h2, hit⟩ := hU (xg (n + 2)) _ _ _ (hg (n + 2)) (xg_irrational (by omega))
    (by have : (1 : ℤ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num); omega)
    (xg_root (by omega))
    Nat.one_le_two_pow ha hb hc (n + 2)
  rw [log_hg] at h2
  have hi : 5 * (n + 2) ≤ i + 1 := by
    by_contra h
    exact diag_gap (by omega) i h1 (by omega) hit
  have hi' : 5 * ((n : ℝ) + 2) ≤ i + 1 := by exact_mod_cast hi
  push_cast at h2
  have hpos : 0 < 5 - (α + β) := by linarith
  have := (div_lt_iff₀ hpos).mp hn
  have := le_abs_self β
  have := neg_abs_le β
  have := le_abs_self γ
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [abs_nonneg β, abs_nonneg γ]

/-- **At coefficient `3` the pair needs slope at least `2`.** -/
theorem slope_at_three {α γ : ℝ} (hU : Uniform Hit α 3 γ) : 2 ≤ α := by
  have := slope_plus_height_five hU; linarith

/-- Any uniform window needs slope at least `1`, from `N ≤ i` at one fixed quadratic. -/
theorem slope_ge_one {P : ℝ → ℕ → Prop} {α β γ : ℝ} (hU : Uniform P α β γ) : 1 ≤ α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ha, hb, hc⟩ := ts_height 1
  obtain ⟨n, hn⟩ := exists_nat_gt ((β * Nat.log 2 (hp 1) + γ) / (1 - α))
  obtain ⟨i, h1, h2, -⟩ := hU (ts 1) _ _ _ (hp 1) (ts_irrational 1) one_ne_zero (ts_root 1)
    Nat.one_le_two_pow ha hb hc n
  have hi : (n : ℝ) ≤ i := by exact_mod_cast h1
  have hpos : 0 < 1 - α := by linarith
  have := (div_lt_iff₀ hpos).mp hn
  nlinarith

/-- **The pair frontier at `β = 3`**: slope `3` is admissible, slopes below `2` are not. -/
theorem pair_frontier_three :
    Uniform Hit 3 3 33 ∧ ∀ α γ : ℝ, α < 2 → ¬Uniform Hit α 3 γ :=
  ⟨PairHeightNorm.pair_uniform_three, fun _ _ hα hU => by have := slope_at_three hU; linarith⟩

end NormalNumbers.SqrtTwoRoutes.PairDiagonal
