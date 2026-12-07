/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DelayedTrio

/-!
# The pair `{1, 3}` costs exactly `3 log₂ H` in height; the trio costs at most `log₂ H`

Read `HeightTrio.lean` and `DelayedTrio.lean`.  An earlier family than the small-root one,
centred at `1/2^N`, reached only the coefficient `2`.

**Upper bound.**  `pair_height_window`: if `3x` is an irrational root of `a Y² + b Y + c` with
coefficients `≤ H`, then every `[N, 4N + 3 log₂ H + 23)` has `11` in `x` or in `3x`.
`PairWindow.window_structure` splits an `11`-free window into a zero run of `x` on `[N + 1, i₀)`,
then a zero run of `3x` on `[i₀, N + L)`.  `HeightTrio.zeroRun_height` bounds both: the run of `x`
at height `9H`, through `9a X² + 3b X + c`, and the run of `3x` at height `H`.

**Lower family.**  Let `Q = 2^I` and `t = ts I`, the small root of `t² − 3Q t + 1`.
* `ts_facts`: `0 < t ≤ 2/(3Q)`, and exactly `t = 1/(3Q) + δ` with `δ = t²/(3Q) ≤ 4/(27 Q³)`.
* `t_low`, `t_even`: `t` has zeros on `[0, I)`, then the `1/3` pattern, with zeros at even offsets
  from `I`.  Also `y_low`, `y_high`: `3t = 1/Q + 3δ` has zeros on `[0, I − 1)` and on `[I, 3I)`.
* **`pair_gap`**: neither `t` nor `3t` has `11` at a start `i` with `i + 2 ≤ 3I`.
* `ts_root`, `ts_height`, `ts_irrational`: `3t` is an irrational root of `Y² − 9 · 2^I Y + 9` of
  height `≤ 2^(I+4)`, irrational because `(3Q − 1)² < 9Q² − 4 < (3Q)²`.
* **`pair_height_coeff`**: for `β < 3`, NO uniform pair window `[N, αN + β log₂ H + γ)` holds,
  whatever `α` is.  The witness has `N = 0` and growing `I`.

So at fixed `N` the pair's log-height coefficient is exactly `3`.  The trio `{1, 3, 5}` has
coefficient `1` (`HeightTrio.height_window`, sharp by `DelayedTrio`).  In this family `5t` reads
`11` at `I − 1`, so the third multiplier saves two `log₂ H`.

Numerical control (`experiments/pair_height/pairheight3.py`, exact isqrt, `I ≤ 20`): the first pair
hit is exactly at `3I + 3`, four past the proved gap end, while `5t` hits at `I − 1`.

**Weight.**  A two-sided, exact height coefficient for the pair, and a separation of `2 log₂ H`
between the pair and the trio.  The family varies with `I`, so no single number is involved.  `√2`
at its fixed height is untouched.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairHeight

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin PairSqrtCount DelayedTrio HeightTrio

/-! ## The upper bound -/

/-- **Uniform pair window**: `11` in `x` or `3x` in every `[N, 4N + 3 log₂ H + 23)`. -/
theorem pair_height_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hy : Irrational (3 * x)) (ha0 : a ≠ 0)
    (root : (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 4 * N + 3 * Nat.log 2 H + 23 ∧ Hit x i := by
  by_contra hno
  push Not at hno
  set l := Nat.log 2 H
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := PairWindow.window_structure x N (3 * N + 3 * l + 23)
    (fun i h1 h2 hh => hno i h1 (by omega) (Or.inl hh))
    (fun i h1 h2 hh => hno i h1 (by omega) (Or.inr hh))
  have Hr : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hx : Irrational x := Irrational.of_natCast_mul 3 (by push_cast; exact hy)
  have root' : ((9 * a : ℤ) : ℝ) * x ^ 2 + ((3 * b : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linear_combination root
  have h9a : 9 * a ≠ 0 := by positivity
  have ha' : |((9 * a : ℤ) : ℝ)| ≤ 9 * H := by
    push_cast; rw [abs_mul]; norm_num; linarith
  have hb' : |((3 * b : ℤ) : ℝ)| ≤ 9 * H := by
    push_cast; rw [abs_mul]; norm_num; linarith
  have hc' : |(c : ℝ)| ≤ 9 * H := by linarith
  set F : ℝ := 2 ^ N
  set P : ℝ := 2 ^ l
  have hF : 0 < F := by positivity
  have hP : 0 < P := by positivity
  have hHP : (H : ℝ) < 2 * P := by
    have : H < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
    have : (H : ℝ) < 2 ^ (l + 1) := by exact_mod_cast this
    rw [pow_succ] at this; linarith
  have zx : (2 : ℝ) ^ i₀ ≤ 72 * H * (4 * F ^ 2) := by
    by_cases hi : N + 1 ≤ i₀
    · have := zeroRun_height hx h9a root' (by linarith) ha' hb' hc' (N + 1) i₀ hi hz
      have e : (2 : ℝ) ^ (2 * (N + 1)) = 4 * F ^ 2 := by simp only [F]; ring
      rw [e] at this; linarith
    · have : (2 : ℝ) ^ i₀ ≤ F := pow_le_pow_right₀ (by norm_num) (by omega)
      have : F ≤ F ^ 2 := by
        have : (1 : ℝ) ≤ F := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith
  have z3 := zeroRun_height hy ha0 root Hr ha hb hc i₀ (N + (3 * N + 3 * l + 23)) hL hz3
  have e2 : (2 : ℝ) ^ (2 * i₀) = ((2 : ℝ) ^ i₀) ^ 2 := by ring
  have eL : (2 : ℝ) ^ (N + (3 * N + 3 * l + 23)) = F ^ 4 * P ^ 3 * 2 ^ 23 := by
    simp only [F, P]; ring
  rw [e2, eL] at z3
  have sq : ((2 : ℝ) ^ i₀) ^ 2 ≤ (72 * H * (4 * F ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) zx 2
  have H3 : (H : ℝ) ^ 3 < (2 * P) ^ 3 := pow_lt_pow_left₀ hHP (by positivity) (by norm_num)
  have : F ^ 4 * P ^ 3 * 2 ^ 23 < 8 * H * (72 * H * (4 * F ^ 2)) ^ 2 := by
    calc F ^ 4 * P ^ 3 * 2 ^ 23 < 8 * H * ((2 : ℝ) ^ i₀) ^ 2 := z3
      _ ≤ 8 * H * (72 * H * (4 * F ^ 2)) ^ 2 := by gcongr
  have e3 : 8 * (H : ℝ) * (72 * H * (4 * F ^ 2)) ^ 2 = 663552 * H ^ 3 * F ^ 4 := by ring
  rw [e3] at this
  have : 663552 * (H : ℝ) ^ 3 * F ^ 4 < 663552 * (2 * P) ^ 3 * F ^ 4 := by gcongr
  nlinarith [pow_pos hP 3, pow_pos hF 4]

/-! ## The small-root family -/

/-- The small root of `t² − 3 · 2^I t + 1`. -/
noncomputable def ts (I : ℕ) : ℝ := (3 * 2 ^ I - Real.sqrt (9 * ((2 : ℝ) ^ I) ^ 2 - 4)) / 2

theorem ts_facts (I : ℕ) :
    ts I ^ 2 - 3 * 2 ^ I * ts I + 1 = 0 ∧ 0 < ts I ∧ ts I * (3 * 2 ^ I) ≤ 2 ∧
    ts I = 1 / (3 * 2 ^ I) + ts I ^ 2 / (3 * 2 ^ I) := by
  set Q : ℝ := 2 ^ I
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hD : 0 ≤ 9 * Q ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (9 * Q ^ 2 - 4)
  have hlt : Real.sqrt (9 * Q ^ 2 - 4) < 3 * Q := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have root : ts I ^ 2 - 3 * Q * ts I + 1 = 0 := by unfold ts; nlinarith
  have pos : 0 < ts I := by unfold ts; linarith
  have prod : ts I * (3 * Q + Real.sqrt (9 * Q ^ 2 - 4)) = 2 := by unfold ts; nlinarith
  refine ⟨root, pos, by nlinarith, ?_⟩
  have Q0 : 0 < Q := by positivity
  field_simp
  linarith

/-- The remainder `δ = t − 1/(3Q)` at scale `2^(j+1)`, `j + 1 ≤ 3I`. -/
theorem delta_small {I j : ℕ} (hj : j + 1 ≤ 3 * I) :
    0 ≤ ts I - 1 / (3 * 2 ^ I) ∧ (ts I - 1 / (3 * 2 ^ I)) * 2 ^ (j + 1) ≤ 4 / 27 := by
  obtain ⟨_, pos, le2, split⟩ := ts_facts I
  set Q : ℝ := 2 ^ I
  have Q0 : 0 < Q := by positivity
  have hd : ts I - 1 / (3 * Q) = ts I ^ 2 / (3 * Q) := by linarith
  rw [hd]
  refine ⟨by positivity, ?_⟩
  have tle : ts I ≤ 2 / (3 * Q) := by rw [le_div_iff₀ (by positivity)]; linarith
  have t2 : ts I ^ 2 ≤ (2 / (3 * Q)) ^ 2 := pow_le_pow_left₀ pos.le tle 2
  have hpow : (2 : ℝ) ^ (j + 1) ≤ Q ^ 3 := by
    calc (2 : ℝ) ^ (j + 1) ≤ 2 ^ (3 * I) := pow_le_pow_right₀ (by norm_num) hj
      _ = Q ^ 3 := by simp only [Q]; ring
  calc ts I ^ 2 / (3 * Q) * 2 ^ (j + 1) ≤ (2 / (3 * Q)) ^ 2 / (3 * Q) * Q ^ 3 := by gcongr
    _ = 4 / 27 := by field_simp; ring

/-- A real `K / 2^j + e` with small `e ≥ 0` has digit `0` at `j`. -/
theorem dz {w e : ℝ} {j K : ℕ} (hw : w = K / 2 ^ j + e) (he0 : 0 ≤ e)
    (he1 : e * 2 ^ (j + 1) < 1) : dg w j = 0 := by
  refine dg_zero_near (K := K) ?_ he0 he1
  rw [hw, add_mul, div_mul_cancel₀ _ (by positivity)]
  push_cast; ring

/-- **`t` has zeros on `[0, I)`.** -/
theorem t_low {I j : ℕ} (h2 : j + 1 ≤ I) : dg (ts I) j = 0 := by
  obtain ⟨d0, dle⟩ := delta_small (I := I) (j := j) (by omega)
  refine dz (K := 0) (e := ts I) (by simp) (ts_facts I).2.1.le ?_
  have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) h2
  have : 1 / (3 * (2 : ℝ) ^ I) * 2 ^ (j + 1) ≤ 1 / 3 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have e : ts I * 2 ^ (j + 1) = 1 / (3 * 2 ^ I) * 2 ^ (j + 1) +
      (ts I - 1 / (3 * 2 ^ I)) * 2 ^ (j + 1) := by ring
  rw [e]; linarith

theorem four_pow (m : ℕ) : ∃ k : ℕ, 4 ^ m = 3 * k + 1 := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih => obtain ⟨k, hk⟩ := ih; exact ⟨4 * k + 1, by rw [pow_succ, hk]; ring⟩

/-- **`t` has a zero at every even offset `I + 2m` below `3I`.** -/
theorem t_even {I m : ℕ} (h3 : I + 2 * m + 1 ≤ 3 * I) : dg (ts I) (I + 2 * m) = 0 := by
  set j := I + 2 * m
  obtain ⟨d0, dle⟩ := delta_small (I := I) (j := j) h3
  obtain ⟨k, hk⟩ := four_pow m
  refine dz (K := k) (e := 1 / (3 * 2 ^ j) + (ts I - 1 / (3 * 2 ^ I))) ?_ (by positivity) ?_
  · have e2 : (1 : ℝ) / (3 * 2 ^ I) = k / 2 ^ j + 1 / (3 * 2 ^ j) := by
      have hj : (2 : ℝ) ^ j = 2 ^ I * 4 ^ m := by
        simp only [j]; rw [pow_add, pow_mul]; norm_num
      have hk' : (4 : ℝ) ^ m = 3 * k + 1 := by exact_mod_cast hk
      rw [hj, hk']; field_simp
    linarith
  · have : 1 / (3 * (2 : ℝ) ^ j) * 2 ^ (j + 1) = 2 / 3 := by rw [pow_succ]; field_simp
    rw [add_mul]; linarith

/-- **`3t` has zeros on `[0, I − 1)`.** -/
theorem y_low {I j : ℕ} (h2 : j + 2 ≤ I) : dg (3 * ts I) j = 0 := by
  obtain ⟨d0, dle⟩ := delta_small (I := I) (j := j) (by omega)
  refine dz (K := 0) (e := 3 * ts I) (by simp) (by have := (ts_facts I).2.1; positivity) ?_
  have : (2 : ℝ) ^ (j + 1) * 2 ≤ 2 ^ I := by
    calc (2 : ℝ) ^ (j + 1) * 2 = 2 ^ (j + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h2
  have : 1 / (2 : ℝ) ^ I * 2 ^ (j + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have e : 3 * ts I * 2 ^ (j + 1) = 1 / (2 : ℝ) ^ I * 2 ^ (j + 1) +
      3 * ((ts I - 1 / (3 * 2 ^ I)) * 2 ^ (j + 1)) := by field_simp; ring
  rw [e]; linarith

/-- **`3t` has zeros on `[I, 3I)`.** -/
theorem y_high {I j : ℕ} (h1 : I ≤ j) (h3 : j + 1 ≤ 3 * I) : dg (3 * ts I) j = 0 := by
  obtain ⟨d0, dle⟩ := delta_small (I := I) (j := j) h3
  refine dz (K := 2 ^ (j - I)) (e := 3 * (ts I - 1 / (3 * 2 ^ I))) ?_ (by positivity) ?_
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [show I + d - I = d by omega]; push_cast
    rw [pow_add]; field_simp; ring
  · rw [mul_assoc]; linarith

/-- **The pair gap**: no `11` in `t` or `3t` at a start `i` with `i + 2 ≤ 3I`. -/
theorem pair_gap {I : ℕ} (i : ℕ) (h2 : i + 2 ≤ 3 * I) : ¬Hit (ts I) i := by
  have hx : dg (ts I) i = 0 ∨ dg (ts I) (i + 1) = 0 := by
    by_cases hi : i + 1 ≤ I
    · exact Or.inl (t_low hi)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show I ≤ i by omega)
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        have := t_even (I := I) (m := m) (by omega)
        rwa [show I + 2 * m = i by omega] at this
      · right
        have := t_even (I := I) (m := m + 1) (by omega)
        rwa [show I + 2 * (m + 1) = i + 1 by omega] at this
  have hy : dg (3 * ts I) i = 0 ∨ dg (3 * ts I) (i + 1) = 0 := by
    by_cases hi : i + 2 ≤ I
    · exact Or.inl (y_low hi)
    · by_cases hi' : i + 1 = I
      · exact Or.inr (y_high (by omega) (by omega))
      · exact Or.inl (y_high (by omega) (by omega))
  unfold Hit
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · rcases hx with h | h <;> omega
  · rcases hy with h | h <;> omega

/-- The height bound `2^(I+4)`. -/
def hp (I : ℕ) : ℕ := 2 ^ (I + 4)

theorem log_hp (I : ℕ) : Nat.log 2 (hp I) = I + 4 := Nat.log_pow (by norm_num) _

/-- `3t` is a root of `Y² − 9 · 2^I Y + 9`. -/
theorem ts_root (I : ℕ) :
    ((1 : ℤ) : ℝ) * (3 * ts I) ^ 2 + ((-(9 * 2 ^ I) : ℤ) : ℝ) * (3 * ts I) + ((9 : ℤ) : ℝ) = 0 := by
  have r := (ts_facts I).1
  push_cast
  linear_combination 9 * r

theorem ts_height (I : ℕ) :
    |((1 : ℤ) : ℝ)| ≤ (hp I : ℝ) ∧ |((-(9 * 2 ^ I) : ℤ) : ℝ)| ≤ (hp I : ℝ) ∧
    |((9 : ℤ) : ℝ)| ≤ (hp I : ℝ) := by
  have e : ((hp I : ℕ) : ℝ) = 16 * 2 ^ I := by unfold hp; push_cast; rw [pow_add]; norm_num; ring
  have hQ : (1 : ℝ) ≤ 2 ^ I := one_le_pow₀ (by norm_num)
  rw [e]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_one]; linarith
  · rw [abs_neg, abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by norm_num)]; linarith

theorem ts_irrational (I : ℕ) : Irrational (3 * ts I) := by
  set S : ℕ := 3 * 2 ^ I with hSdef
  have hS3 : 3 ≤ S := by
    have : 1 ≤ 2 ^ I := Nat.one_le_two_pow
    omega
  have hle : 4 ≤ S ^ 2 := by nlinarith
  set D := S ^ 2 - 4 with hDdef
  have hsq : ¬IsSquare D := by
    rintro ⟨r, hr⟩
    have lo : S - 1 < r := by
      by_contra h
      push Not at h
      have : r * r ≤ (S - 1) * (S - 1) := Nat.mul_le_mul h h
      have : (S - 1) * (S - 1) + 2 * S = S ^ 2 + 1 := by
        obtain ⟨u, hu⟩ : ∃ u, S = u + 1 := ⟨S - 1, by omega⟩
        rw [hu]; simp only [Nat.add_sub_cancel]; ring
      omega
    have hi : r < S := by
      by_contra h
      push Not at h
      have : S * S ≤ r * r := Nat.mul_le_mul h h
      have : S ^ 2 = S * S := by ring
      omega
    omega
  have hs : Irrational (Real.sqrt (D : ℝ)) := irrational_sqrt_natCast_iff.mpr hsq
  have hDr : (D : ℝ) = 9 * ((2 : ℝ) ^ I) ^ 2 - 4 := by
    rw [hDdef, Nat.cast_sub hle, hSdef]; push_cast; ring
  rw [hDr] at hs
  have ht : Irrational (ts I) := by
    have := (hs.natCast_sub S).div_natCast (m := 2) (by norm_num)
    rw [hSdef] at this
    push_cast at this
    unfold ts; exact this
  have := ht.natCast_mul (m := 3) (by norm_num)
  push_cast at this
  exact this

/-- **The pair's log-height coefficient is at least `3`, whatever the slope.** -/
theorem pair_height_coeff {α β γ : ℝ} (hβ : β < 3) :
    ¬∀ (x : ℝ) (a b c : ℤ) (H : ℕ), Irrational (3 * x) → a ≠ 0 →
      (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0 → 1 ≤ H →
      |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < α * N + β * Nat.log 2 H + γ ∧ Hit x i := by
  intro hall
  obtain ⟨n, hn⟩ := exists_nat_gt ((4 * β + γ + 1) / (3 - β))
  obtain ⟨ha, hb, hc⟩ := ts_height n
  obtain ⟨i, -, h2, hit⟩ := hall (ts n) _ _ _ (hp n) (ts_irrational n) one_ne_zero
    (ts_root n) Nat.one_le_two_pow ha hb hc 0
  rw [log_hp] at h2
  have hi : 3 * n ≤ i + 1 := by
    by_contra hlt
    exact pair_gap i (by omega) hit
  have hi' : 3 * (n : ℝ) ≤ i + 1 := by exact_mod_cast hi
  push_cast at h2
  have hpos : 0 < 3 - β := by linarith
  have := (div_lt_iff₀ hpos).mp hn
  nlinarith

end NormalNumbers.SqrtTwoRoutes.PairHeight
