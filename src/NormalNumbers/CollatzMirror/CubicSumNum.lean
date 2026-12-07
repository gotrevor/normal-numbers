/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicCritMass

/-!
# `Cubic7`: the per-term geometric bounds (lane G, lap 42)

Each term of the sharp per-pair count, weighted by its step mass, is bounded by a geometric term
uniform in the depth `n`.  The device: `3 ≤ (7/4)^2`, so a count `3^x` against `J` joint steps
(`65/189`) and `V` value steps (`5/9`) is `≤ (7/4)^{2x − 2J − V}·a₁^J·b₁^V` with
`a₁ = (7/4)^2·65/189 = 3185/3024` and `b₁ = (7/4)·5/9 = 35/36` (`three_pow_conv`); the window
lengths satisfy a linear inequality (checked by `omega`) that makes the `(7/4)`-exponent decay.

* `inner_term_le`: inner term at `ω`, `≤ (7/4)^{12} a₁^5 (a₁²/(7/4))^{⌊(ω−4)/2⌋}`.
* `level_term_le` (`3l + 5 ≤ n`), `cap_term_le` (`n < 3l + 5`): level terms, rate `a₁²/(7/4)`.
* `crit_term_le` (`3l + 5 ≤ n`, `K ≤ n + 1`): critical terms, rate `(a₁·36/35)²/(7/4)` in `l` and
  `35/36` in `K`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset

/-! ### Products over windows -/

theorem prod_Ico_le_windows {f : ℕ → ℝ} {n j₁ j₂ : ℕ} {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (h2 : 2 ≤ j₁) (h12 : j₁ ≤ j₂) (h2n : j₂ ≤ n) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1)
    (hα : ∀ k, 2 ≤ k → k < j₁ → f k ≤ α) (hβ : ∀ k, j₁ ≤ k → k < j₂ → f k ≤ β) :
    ∏ k ∈ Ico 2 n, f k ≤ α ^ (j₁ - 2) * β ^ (j₂ - j₁) := by
  rw [← prod_Ico_consecutive f h2 (h12.trans h2n), ← prod_Ico_consecutive f h12 h2n]
  have hA : ∏ k ∈ Ico 2 j₁, f k ≤ α ^ (j₁ - 2) := by
    calc _ ≤ ∏ _k ∈ Ico 2 j₁, α :=
          prod_le_prod₀ (fun k _ => hf0 k) (fun k hk => by
            rw [mem_Ico] at hk; exact hα k hk.1 hk.2)
      _ = _ := by rw [prod_const, Nat.card_Ico]
  have hB : ∏ k ∈ Ico j₁ j₂, f k ≤ β ^ (j₂ - j₁) := by
    calc _ ≤ ∏ _k ∈ Ico j₁ j₂, β :=
          prod_le_prod₀ (fun k _ => hf0 k) (fun k hk => by
            rw [mem_Ico] at hk; exact hβ k hk.1 hk.2)
      _ = _ := by rw [prod_const, Nat.card_Ico]
  have hC : ∏ k ∈ Ico j₂ n, f k ≤ 1 := prod_le_one₀ (fun k _ => hf0 k) (fun k _ => hf1 k)
  have h0B : 0 ≤ ∏ k ∈ Ico j₁ j₂, f k := prod_nonneg fun k _ => hf0 k
  have h0C : 0 ≤ ∏ k ∈ Ico j₂ n, f k := prod_nonneg fun k _ => hf0 k
  calc (∏ k ∈ Ico 2 j₁, f k) * ((∏ k ∈ Ico j₁ j₂, f k) * ∏ k ∈ Ico j₂ n, f k)
      ≤ α ^ (j₁ - 2) * (β ^ (j₂ - j₁) * 1) :=
        mul_le_mul hA (mul_le_mul hB hC h0C (by positivity)) (mul_nonneg h0B h0C)
          (by positivity)
    _ = _ := by ring

theorem inflρ_le_one (M P a b k : ℕ) : inflρ M P a b k ≤ 1 := by
  unfold inflρ; split_ifs <;> norm_num

theorem critρ_le_one (l P a b K k : ℕ) : critρ l P a b K k ≤ 1 := by
  unfold critρ; split_ifs
  · exact inflρ_le_one _ _ _ _ _
  · norm_num
  · norm_num

/-! ### The conversion `3 ≤ (7/4)^2` -/

/-- The joint rate `a₁ = (7/4)^2·65/189`. -/
noncomputable abbrev aJ : ℝ := (7 / 4) ^ 2 * (65 / 189)

/-- The value rate `b₁ = (7/4)·5/9`. -/
noncomputable abbrev bV : ℝ := (7 / 4) * (5 / 9)

theorem one_le_aJ : (1 : ℝ) ≤ aJ := by norm_num [aJ]
theorem bV_nonneg : (0 : ℝ) ≤ bV := by norm_num [bV]
theorem bV_le_one : bV ≤ 1 := by norm_num [bV]

theorem three_pow_conv {x J V c d : ℕ} (h : 2 * x + d ≤ 2 * J + V + c) :
    (3 : ℝ) ^ x * (65 / 189) ^ J * (5 / 9) ^ V * (7 / 4) ^ d ≤
      (7 / 4) ^ c * aJ ^ J * bV ^ V := by
  have h1 : (3 : ℝ) ^ x ≤ (7 / 4) ^ (2 * x) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) x
  have h2 : (7 / 4 : ℝ) ^ (2 * x + d) ≤ (7 / 4) ^ (2 * J + V + c) :=
    pow_le_pow_right₀ (by norm_num) h
  calc (3 : ℝ) ^ x * (65 / 189) ^ J * (5 / 9) ^ V * (7 / 4) ^ d
      ≤ (7 / 4) ^ (2 * x) * (65 / 189) ^ J * (5 / 9) ^ V * (7 / 4) ^ d := by gcongr
    _ = (7 / 4) ^ (2 * x + d) * ((65 / 189) ^ J * (5 / 9) ^ V) := by rw [pow_add]; ring
    _ ≤ (7 / 4) ^ (2 * J + V + c) * ((65 / 189) ^ J * (5 / 9) ^ V) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
        simp only [aJ, bV]
        rw [pow_add, pow_add, pow_mul, mul_pow, mul_pow]; ring

/-! ### The four term families -/

/-- **Inner term.** -/
theorem inner_term_le (n ω : ℕ) (hn : 2 ≤ n) (hω : ω ≤ n + 1) :
    (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
      ∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) k ≤
      (7 / 4) ^ 12 * aJ ^ 5 * (aJ ^ 2 / (7 / 4)) ^ ((ω - 4) / 2) := by
  have hprod := prod_Ico_le_windows (n := n) (α := 65 / 189) (β := 5 / 9)
    (j₁ := min (max 2 (ω - 3)) n)
    (j₂ := min (max (min (max 2 (ω - 3)) n) (min (n + 1) (ω + (ω - 4) / 2) - 1)) n)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (inflρ_nonneg 0 (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)))
    (inflρ_le_one 0 (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)))
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)])
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩]; split_ifs <;> norm_num)
  set J := min (max 2 (ω - 3)) n - 2 with hJ
  set V := min (max (min (max 2 (ω - 3)) n) (min (n + 1) (ω + (ω - 4) / 2) - 1)) n -
    min (max 2 (ω - 3)) n with hV
  set h := (ω - 4) / 2 with hh
  have hconv := three_pow_conv (x := min ω (n - h)) (J := J) (V := V) (c := 12) (d := h)
    (by omega)
  have hJh : J ≤ 2 * h + 5 := by omega
  have hP0 : 0 ≤ ∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) ω (min (n + 1) (ω + h)) k :=
    prod_nonneg fun k _ => inflρ_nonneg _ _ _ _ _
  have key : (3 : ℝ) ^ min ω (n - h) *
      (∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) ω (min (n + 1) (ω + h)) k) * (7 / 4) ^ h ≤
      (7 / 4) ^ 12 * aJ ^ 5 * (aJ ^ 2) ^ h := by
    calc _ ≤ (3 : ℝ) ^ min ω (n - h) * ((65 / 189) ^ J * (5 / 9) ^ V) * (7 / 4) ^ h := by
          gcongr
      _ = (3 : ℝ) ^ min ω (n - h) * (65 / 189) ^ J * (5 / 9) ^ V * (7 / 4) ^ h := by ring
      _ ≤ (7 / 4) ^ 12 * aJ ^ J * bV ^ V := hconv
      _ ≤ (7 / 4) ^ 12 * aJ ^ (2 * h + 5) * 1 := by
          gcongr
          · exact one_le_aJ
          · exact pow_le_one₀ bV_nonneg bV_le_one
      _ = _ := by rw [pow_add, pow_mul]; ring
  rw [div_pow (aJ ^ 2), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact key

/-- **Level term** (uncapped regime `3l + 5 ≤ n`). -/
theorem level_term_le (n l : ℕ) (hl : 3 * l + 5 ≤ n) :
    (3 : ℝ) ^ (9 + 2 * l) *
      ∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) k ≤
      (7 / 4) ^ 14 * aJ * (aJ ^ 2 / (7 / 4)) ^ l := by
  have hprod := prod_Ico_le_windows (n := n) (α := 65 / 189) (β := 5 / 9)
    (j₁ := 3 + 2 * l) (j₂ := 5 + 3 * l)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (inflρ_nonneg 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)))
    (inflρ_le_one 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)))
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)])
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩]; split_ifs <;> norm_num)
  have hconv := three_pow_conv (x := 9 + 2 * l) (J := 3 + 2 * l - 2) (V := 5 + 3 * l - (3 + 2 * l))
    (c := 14) (d := l) (by omega)
  have key : (3 : ℝ) ^ (9 + 2 * l) *
      (∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) k) *
        (7 / 4) ^ l ≤
      (7 / 4) ^ 14 * aJ * (aJ ^ 2) ^ l := by
    calc _ ≤ (3 : ℝ) ^ (9 + 2 * l) * ((65 / 189) ^ (3 + 2 * l - 2) *
            (5 / 9) ^ (5 + 3 * l - (3 + 2 * l))) * (7 / 4) ^ l := by gcongr
      _ = (3 : ℝ) ^ (9 + 2 * l) * (65 / 189) ^ (3 + 2 * l - 2) *
            (5 / 9) ^ (5 + 3 * l - (3 + 2 * l)) * (7 / 4) ^ l := by ring
      _ ≤ (7 / 4) ^ 14 * aJ ^ (3 + 2 * l - 2) * bV ^ (5 + 3 * l - (3 + 2 * l)) := hconv
      _ ≤ (7 / 4) ^ 14 * aJ ^ (3 + 2 * l - 2) * 1 := by
          gcongr; exact pow_le_one₀ bV_nonneg bV_le_one
      _ = _ := by rw [show 3 + 2 * l - 2 = 2 * l + 1 by omega, ← pow_mul, pow_succ aJ (2 * l)]; ring
  rw [div_pow (aJ ^ 2), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact key

/-- **Capped level term** (regime `n < 3l + 5`). -/
theorem cap_term_le (n l : ℕ) (hn : 2 ≤ n) (hl : n < 3 * l + 5) (hln : l ≤ n) :
    (3 : ℝ) ^ (n - (l + 1)) *
      ∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) k ≤
      (7 / 4) ^ 3 * aJ * (aJ ^ 2 / (7 / 4)) ^ l := by
  have hprod := prod_Ico_le_windows (n := n) (α := 65 / 189) (β := 5 / 9)
    (j₁ := min (3 + 2 * l) n) (j₂ := n)
    (by norm_num) (by norm_num) (by omega) (by omega) le_rfl
    (inflρ_nonneg 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)))
    (inflρ_le_one 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)))
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)])
    (fun k hk1 hk2 => by
      unfold inflρ; rw [if_pos ⟨by omega, by omega, by omega⟩]; split_ifs <;> norm_num)
  have hconv := three_pow_conv (x := n - (l + 1)) (J := min (3 + 2 * l) n - 2)
    (V := n - min (3 + 2 * l) n) (c := 3) (d := l) (by omega)
  have key : (3 : ℝ) ^ (n - (l + 1)) *
      (∏ k ∈ Ico 2 n, inflρ 0 (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) k) *
        (7 / 4) ^ l ≤
      (7 / 4) ^ 3 * aJ * (aJ ^ 2) ^ l := by
    calc _ ≤ (3 : ℝ) ^ (n - (l + 1)) * ((65 / 189) ^ (min (3 + 2 * l) n - 2) *
            (5 / 9) ^ (n - min (3 + 2 * l) n)) * (7 / 4) ^ l := by gcongr
      _ = (3 : ℝ) ^ (n - (l + 1)) * (65 / 189) ^ (min (3 + 2 * l) n - 2) *
            (5 / 9) ^ (n - min (3 + 2 * l) n) * (7 / 4) ^ l := by ring
      _ ≤ (7 / 4) ^ 3 * aJ ^ (min (3 + 2 * l) n - 2) * bV ^ (n - min (3 + 2 * l) n) := hconv
      _ ≤ (7 / 4) ^ 3 * aJ ^ (2 * l + 1) * 1 := by
          gcongr
          · exact one_le_aJ
          · omega
          · exact pow_le_one₀ bV_nonneg bV_le_one
      _ = _ := by rw [← pow_mul, pow_succ aJ (2 * l)]; ring
  rw [div_pow (aJ ^ 2), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact key

/-- `b₁^{K − m} ≤ b₁^K (36/35)^m`. -/
theorem bV_pow_sub_le (K m : ℕ) : bV ^ (K - m) ≤ bV ^ K * (36 / 35) ^ m := by
  have h1 : bV ^ (K - m + m) ≤ bV ^ K := pow_le_pow_of_le_one bV_nonneg bV_le_one (by omega)
  have h2 : bV ^ m * (36 / 35) ^ m = 1 := by rw [← mul_pow]; norm_num [bV]
  calc bV ^ (K - m) = bV ^ (K - m) * (bV ^ m * (36 / 35) ^ m) := by rw [h2, mul_one]
    _ = bV ^ (K - m + m) * (36 / 35) ^ m := by rw [pow_add]; ring
    _ ≤ bV ^ K * (36 / 35) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Critical term** (regime `3l + 5 ≤ n`, depth `K ≤ n + 1`). -/
theorem crit_term_le (n l K : ℕ) (hl : 3 * l + 5 ≤ n) (hK : K ≤ n + 1) :
    2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
      ∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k ≤
      2 * (7 / 4) ^ 8 * aJ ^ 2 * (36 / 35) ^ 5 *
        (aJ ^ 2 * (36 / 35) ^ 2 / (7 / 4)) ^ l * bV ^ K := by
  have hprod := prod_Ico_le_windows (n := n) (α := 65 / 189) (β := 5 / 9)
    (j₁ := 4 + 2 * l) (j₂ := max (5 + 3 * l) (min (K - 1) n))
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (critρ_nonneg l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K)
    (critρ_le_one l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K)
    (fun k hk1 hk2 => by
      unfold critρ inflρ
      rw [if_pos (by omega), if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)])
    (fun k hk1 hk2 => by
      unfold critρ inflρ
      by_cases hk : k < 5 + 3 * l
      · rw [if_pos hk, if_pos ⟨by omega, by omega, by omega⟩, if_neg (by omega)]
      · rw [if_neg hk, if_pos ⟨by omega, by omega⟩])
  set V := max (5 + 3 * l) (min (K - 1) n) - (4 + 2 * l) with hV
  have hconv := three_pow_conv (x := (K + (7 + l)) / 2) (J := 4 + 2 * l - 2) (V := V)
    (c := 8) (d := l) (by omega)
  have hbV : bV ^ V ≤ bV ^ K * (36 / 35) ^ (5 + 2 * l) :=
    (pow_le_pow_of_le_one bV_nonneg bV_le_one (show K - (5 + 2 * l) ≤ V by omega)).trans
      (bV_pow_sub_le K (5 + 2 * l))
  have key : (3 : ℝ) ^ ((K + (7 + l)) / 2) *
      (∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k) *
        (7 / 4) ^ l ≤
      (7 / 4) ^ 8 * aJ ^ 2 * (36 / 35) ^ 5 * ((aJ ^ 2) ^ l * ((36 / 35) ^ 2) ^ l) * bV ^ K := by
    calc _ ≤ (3 : ℝ) ^ ((K + (7 + l)) / 2) * ((65 / 189) ^ (4 + 2 * l - 2) * (5 / 9) ^ V) *
            (7 / 4) ^ l := by gcongr
      _ = (3 : ℝ) ^ ((K + (7 + l)) / 2) * (65 / 189) ^ (4 + 2 * l - 2) * (5 / 9) ^ V *
            (7 / 4) ^ l := by ring
      _ ≤ (7 / 4) ^ 8 * aJ ^ (4 + 2 * l - 2) * bV ^ V := hconv
      _ ≤ (7 / 4) ^ 8 * aJ ^ (4 + 2 * l - 2) * (bV ^ K * (36 / 35) ^ (5 + 2 * l)) := by
          gcongr
      _ = _ := by
          rw [show 4 + 2 * l - 2 = 2 + 2 * l by omega, pow_add, pow_add, pow_mul, pow_mul]
          ring
  have h74 : (0 : ℝ) < (7 / 4) ^ l := by positivity
  have hR : 2 * (7 / 4) ^ 8 * aJ ^ 2 * (36 / 35) ^ 5 *
      (aJ ^ 2 * (36 / 35) ^ 2 / (7 / 4)) ^ l * bV ^ K =
      2 * ((7 / 4) ^ 8 * aJ ^ 2 * (36 / 35) ^ 5 * ((aJ ^ 2) ^ l * ((36 / 35) ^ 2) ^ l) *
        bV ^ K) / (7 / 4) ^ l := by
    rw [show (aJ ^ 2 * (36 / 35) ^ 2 / (7 / 4) : ℝ) ^ l =
      (aJ ^ 2) ^ l * ((36 / 35 : ℝ) ^ 2) ^ l / (7 / 4) ^ l by rw [div_pow, mul_pow]]
    generalize (aJ ^ 2) ^ l = A
    generalize ((36 / 35 : ℝ) ^ 2) ^ l = B
    generalize (7 / 4 : ℝ) ^ l = C
    ring
  rw [hR, le_div_iff₀ h74]
  calc 2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
        (∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k) *
        (7 / 4) ^ l
      = 2 * ((3 : ℝ) ^ ((K + (7 + l)) / 2) *
        (∏ k ∈ Ico 2 n, critρ l (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) K k) *
        (7 / 4) ^ l) := by ring
    _ ≤ _ := by linarith [key]

end NormalNumbers.CollatzMirror.Sibling
