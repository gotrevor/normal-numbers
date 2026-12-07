/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixLimit
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-!
# The endpoint `3/1552` is sharp at every initial phase

`SixPhase.member_of_six_endpoint p₀` reads the six `S0` translates at phase `p₀`:
stream `(m, 2^p₀ j mod 15)`.  `SixLimit.six_limit` defeats every looser tolerance at phase `0`.
Here the witness is transported to phase `p`: `y = 2^p x`.  Since
`2^p (m x + j/15) = m y + (2^p j mod 15)/15 + ⌊2^p j / 15⌋`, every digit of stream
`(m, 2^p j mod 15)` of `y` is digit `n + p` of stream `(m, j)` of `x` (`stream_shift`,
`digit_pow_mul`), so `ones_y(N) = ones_x(N + p) - ones_x(p)` (`ones_shift`): the error is at most
`p` extra digits, absorbed at the intermediate tolerance `(τ + 3/1552)/2`.  No trio member of `y` is
fully recurrent, since an occurrence in `2^p w` at `n` is one in `w` at `n + p` (`rec3_of_pow_mul`).
The witness depends on `p`, not on `τ`.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixLimitPhase

open NormalNumbers TriplePin OnesTransfer TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence SixPhase

/-- Digits of `2^p z` are the digits of `z` shifted by `p`. -/
theorem digit_pow_mul (z : ℝ) (p i : ℕ) :
    digitOf 2 (Int.fract (2 ^ p * z)) i = digitOf 2 (Int.fract z) (p + i) := by
  induction p generalizing i with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, MenuCoverEleven.digit_two_mul, ih]
    congr 1; omega

theorem dg_pow_mul (z : ℝ) (p i : ℕ) : dg (2 ^ p * z) i = dg z (p + i) := digit_pow_mul z p i

theorem dg_add_int (z : ℝ) (k : ℤ) (i : ℕ) : dg (z + k) i = dg z i := by
  unfold dg; rw [Int.fract_add_intCast]

/-- Ones of a prefix split at `p`. -/
theorem ones_add (z : ℝ) (p N : ℕ) :
    onesCount z (p + N) = onesCount z p +
      ((Finset.range N).filter fun n => dg z (p + n) = 1).card := by
  unfold onesCount
  simp only [Finset.card_filter]
  exact Finset.sum_range_add _ p N

/-- Ones of `2^p z` are ones of `z` from digit `p` on. -/
theorem ones_shift (z : ℝ) (k : ℤ) (p N : ℕ) :
    onesCount (2 ^ p * z + k) N + onesCount z p = onesCount z (p + N) := by
  rw [ones_add]
  unfold onesCount
  simp only [dg_add_int, dg_pow_mul]
  ring

/-- Stream `(m, 2^p j mod 15)` of `2^p x` is `2^p` times stream `(m, j)` of `x`, minus an
integer. -/
theorem stream_shift (m j p : ℕ) (x : ℝ) :
    stream m (2 ^ p * j % 15) (2 ^ p * x) =
      2 ^ p * stream m j x + ((-(2 ^ p * j / 15 : ℕ) : ℤ) : ℝ) := by
  have h : ((2 ^ p * j % 15 : ℕ) : ℝ) + 15 * ((2 ^ p * j / 15 : ℕ) : ℝ) = (2 : ℝ) ^ p * j := by
    have := Nat.mod_add_div (2 ^ p * j) 15
    exact_mod_cast this
  unfold stream
  rw [Int.cast_neg, Int.cast_natCast]
  linear_combination (1 / 15 : ℝ) * h

theorem ones_stream (m j p N : ℕ) (x : ℝ) :
    onesCount (stream m (2 ^ p * j % 15) (2 ^ p * x)) N + onesCount (stream m j x) p =
      onesCount (stream m j x) (p + N) := by
  rw [stream_shift]; exact ones_shift _ _ p N

theorem onesCount_le (z : ℝ) (N : ℕ) : onesCount z N ≤ N := by
  unfold onesCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- An occurrence in `2^p w` at `n` is an occurrence in `w` at `p + n`. -/
theorem rec3_of_pow_mul {w : ℝ} {p t : ℕ} (h : Rec3 (2 ^ p * w) t) : Rec3 w t := by
  intro N
  obtain ⟨n, hn, ho⟩ := h N
  refine ⟨p + n, by omega, fun j hj => ?_⟩
  have := ho j hj
  rw [digit_pow_mul] at this
  rw [← this, add_assoc]

theorem mul_comm_pow (m p : ℕ) (x : ℝ) : (m : ℝ) * (2 ^ p * x) = 2 ^ p * (m * x) := by ring

/-- The transported witness. -/
noncomputable def y (p : ℕ) : ℝ := 2 ^ p * SixLimit.x

theorem y_irrational (p : ℕ) : Irrational (y p) := by
  unfold y
  have := SixLimit.x_irrational.natCast_mul (m := 2 ^ p) (by positivity)
  simpa using this

theorem y_not_member (p : ℕ) :
    ¬ ((∀ t < 8, Rec3 (y p) t) ∨ (∀ t < 8, Rec3 (3 * y p) t) ∨ ∀ t < 8, Rec3 (5 * y p) t) := by
  intro h
  apply SixLimit.not_member
  unfold y at h
  have e3 := mul_comm_pow 3 p SixLimit.x
  have e5 := mul_comm_pow 5 p SixLimit.x
  push_cast at e3 e5
  rw [e3, e5] at h
  rcases h with h | h | h
  · exact Or.inl fun t ht => rec3_of_pow_mul (h t ht)
  · exact Or.inr (Or.inl fun t ht => rec3_of_pow_mul (h t ht))
  · exact Or.inr (Or.inr fun t ht => rec3_of_pow_mul (h t ht))

/-- Every looser tolerance is met by `y p` at phase `p`. -/
theorem y_sharp (p : ℕ) {τ : ℝ} (hτ : 3 / 1552 < τ) (L : ℕ) : ∃ N ≥ L, ∀ s ∈ streams9,
    |(onesCount (stream s.1 (2 ^ p * s.2 % 15) (y p)) N : ℝ) - N / 2| ≤ τ * N := by
  set τ' : ℝ := (τ + 3 / 1552) / 2
  have h1 : 3 / 1552 < τ' := by simp only [τ']; linarith
  have h2 : τ' < τ := by simp only [τ']; linarith
  have h0 : 0 < τ' := by linarith
  obtain ⟨K, hK⟩ := exists_nat_ge ((τ' * p + p / 2) / (τ - τ'))
  obtain ⟨N', hN', hf⟩ := SixLimit.sharp h1 (L + p + K)
  refine ⟨N' - p, by omega, fun s hs => ?_⟩
  have hb := hf s hs
  have he := ones_stream s.1 s.2 p (N' - p) SixLimit.x
  rw [show p + (N' - p) = N' by omega] at he
  have hp := onesCount_le (stream s.1 s.2 SixLimit.x) p
  unfold y
  generalize onesCount (stream s.1 (2 ^ p * s.2 % 15) (2 ^ p * SixLimit.x)) (N' - p) = a at he ⊢
  generalize onesCount (stream s.1 s.2 SixLimit.x) p = c at he hp
  generalize onesCount (stream s.1 s.2 SixLimit.x) N' = d at he hb
  have hN'r : ((N' - p : ℕ) : ℝ) = N' - p := by rw [Nat.cast_sub (by omega)]
  rw [hN'r]
  have her : (a : ℝ) = d - c := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast he
  have hpr : (c : ℝ) ≤ p := by exact_mod_cast hp
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hKr : (τ' * p + p / 2) / (τ - τ') ≤ K := hK
  rw [div_le_iff₀ (by linarith)] at hKr
  have hNK : ((L + p + K : ℕ) : ℝ) ≤ N' := by exact_mod_cast hN'
  push_cast at hNK
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hbig : τ' * p + p / 2 ≤ (τ - τ') * (N' - p) := by nlinarith
  rw [her, abs_le] at ⊢
  have hb' := abs_le.mp hb
  constructor <;> nlinarith

/-- **The endpoint `3/1552` is sharp at every phase `p`.** -/
theorem six_limit_phase (p : ℕ) : ∃ y : ℝ, Irrational y ∧
    ¬ ((∀ t < 8, Rec3 y t) ∨ (∀ t < 8, Rec3 (3 * y) t) ∨ ∀ t < 8, Rec3 (5 * y) t) ∧
    ∀ τ : ℝ, 3 / 1552 < τ → ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p * s.2 % 15) y) N : ℝ) - N / 2| ≤ τ * N :=
  ⟨y p, y_irrational p, y_not_member p, fun _ hτ L => y_sharp p hτ L⟩

end NormalNumbers.SqrtTwoRoutes.SixLimitPhase
