/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OrderGrid

/-!
# Two resonant factors: linear one-block width at unbounded combined order (direction H)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

If `h ∣ (2^A - 1)(2^B - 1)` then `1 ≡ 2^A + 2^B - 2^(A+B) (mod h)`.  Write `v = a + 2c` (even
bits, odd bits shifted down) and let `M` be the base-4 all-ones mask over `c`'s positions, so
`M - c` is the complementary submask.  Then
`F = a + 2^(A+1) c + 2^(B+1) c + 2^(A+B+1) (M - c) ≡ v + 2^(A+B+1) M (mod h)`,
a fixed offset; with spacing `A ≥ b + 2`, `B ≥ A + b + 2` all four parts are separated by zero
bits, so `F` is legal.

* `q4_compl`: `M - c` is base-4 `{0,1}` when `c` is and `c < 4^j` (`M = G j`).
* `two_factor`: `h ≤ 2^b` (`b ≥ 1`), `h ∣ (2^A - 1)(2^B - 1)` with the spacing above: every
  residue is a legal `F < 2^(A+B+b+2)`.
* `cover_of_two`: `h = d e`, `d ∣ 2^T - 1`, `e ∣ 2^U - 1`, `h ≤ 2^b`: every residue is a legal
  `F < 2^(4b + 2T + U + 5)` (choose `A`, `B` the least admissible multiples of `T`, `U`).
* `order_example`: for `h_t = (2^t - 1)(2^(t+1) - 1)`, `h_t ∣ 2^n - 1` forces `t (t+1) ∣ n`, so
  `OrderGrid.cover_orderOf` gives width `≥ 2 t (t+1)` there while `cover_of_two` gives `O(t)`
  (`h_t < 2^(2t+1)`).

**POSITIVE (kernel), elementary.**  One-block width `O(b + T + U)` for two resonant factors,
independent of `lcm(T, U)`.  Scope: moduli with at most two small-order factors; the general
linear-width problem (every odd `h ≤ 2^b` at width `O(b)`) stays OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoFactorGrid

open FibCover NafTriple SwitchGrid PlusOneGrid OrderGrid

theorem q4_inv {c : ℕ} (h : Q4 c) : Q4 (c / 4) ∧ c % 4 ≤ 1 ∧ c = 4 * (c / 4) + c % 4 := by
  cases h with
  | zero => exact ⟨by simpa using Q4.zero, by norm_num, by norm_num⟩
  | four a ha => exact ⟨by simpa using ha, by omega, by omega⟩
  | four_one a ha =>
    refine ⟨?_, by omega, by omega⟩
    rw [show (4 * a + 1) / 4 = a by omega]; exact ha

/-- **Complement inside the even mask.** -/
theorem q4_compl (j : ℕ) : ∀ c : ℕ, Q4 c → c < 4 ^ j → Q4 (G j - c) ∧ c ≤ G j := by
  induction j with
  | zero =>
    intro c _ hc
    have : c = 0 := by simpa using hc
    subst this; exact ⟨.zero, le_rfl⟩
  | succ j ih =>
    intro c hc hcj
    obtain ⟨hq, hd, he⟩ := q4_inv hc
    obtain ⟨h1, h2⟩ := ih (c / 4) hq (by rw [pow_succ] at hcj; omega)
    have hG : G (j + 1) = 4 * G j + 1 := rfl
    refine ⟨?_, by omega⟩
    rw [show G (j + 1) - c = 4 * (G j - c / 4) + (1 - c % 4) by omega]
    exact q4_step h1 (by omega)

/-- **Two-factor cover.** -/
theorem two_factor (h A B b : ℕ) (hb1 : 1 ≤ b) (hA : b + 2 ≤ A) (hB : A + b + 2 ≤ B)
    (hb : h ≤ 2 ^ b)
    (hd : (h : ℤ) ∣ (2 ^ A - 1) * (2 ^ B - 1)) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (A + B + b + 2) ∧ (h : ℤ) ∣ (F : ℤ) - r := by
  have hpos : (0 : ℤ) < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      have h1 : (1 : ℤ) < 2 ^ A := one_lt_pow₀ (by norm_num) (by omega)
      have h2 : (1 : ℤ) < 2 ^ B := one_lt_pow₀ (by norm_num) (by omega)
      have : (2 ^ A - 1 : ℤ) * (2 ^ B - 1) = 0 := by simpa using hd
      rcases mul_eq_zero.mp this with h3 | h3 <;> linarith
    · exact_mod_cast h0
  set j := (b + 1) / 2 with hj
  set M := G j with hM
  have h4j : 2 ^ b ≤ 4 ^ j := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4j' : 4 ^ j ≤ 2 ^ (b + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set s : ℤ := r - 2 ^ (A + B + 1) * M with hs
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = s % h :=
    ⟨(s % h).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')⟩
  have hvb : v < 2 ^ b := by
    have : (v : ℤ) < h := by rw [hv]; exact Int.emod_lt_of_pos _ hpos
    have : v < h := by exact_mod_cast this
    omega
  obtain ⟨a, c, ha, hc, ha2, hc2, he⟩ := split b v hvb
  have hcM : c < 4 ^ j := by omega
  have hev : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨hMc, hcle⟩ := q4_compl j c hc hcM
  have hMlt : M < 4 ^ j := G_lt j
  -- the four blocks
  have hpA : 2 ^ b ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX2 : Fib (2 ^ (A + 1) * c + a) := concat ha.fib hc.fib (by omega)
  have hX2l : 2 ^ (A + 1) * c + a < 2 ^ (A + b) := by
    have e0 : 2 ^ (A + 1) * (c + 1) = 2 ^ A * (2 * (c + 1)) := by ring
    have e1 : 2 ^ A * (2 * (c + 1)) ≤ 2 ^ A * 2 ^ b := Nat.mul_le_mul_left _ (by omega)
    have e2 : 2 ^ (A + b) = 2 ^ A * 2 ^ b := pow_add _ _ _
    have : a < 2 ^ (A + 1) := lt_of_lt_of_le ha2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith
  have hX3 : Fib (2 ^ (B + 1) * c + (2 ^ (A + 1) * c + a)) :=
    concat hX2 hc.fib (lt_of_lt_of_le hX2l (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hX3l : 2 ^ (B + 1) * c + (2 ^ (A + 1) * c + a) < 2 ^ (B + b) := by
    have e0 : 2 ^ (B + 1) * (c + 1) = 2 ^ B * (2 * (c + 1)) := by ring
    have e1 : 2 ^ B * (2 * (c + 1)) ≤ 2 ^ B * 2 ^ b := Nat.mul_le_mul_left _ (by omega)
    have e2 : 2 ^ (B + b) = 2 ^ B * 2 ^ b := pow_add _ _ _
    have : 2 ^ (A + b) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hX4 := concat hX3 hMc.fib
    (lt_of_lt_of_le hX3l
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (B + b) ≤ 2 ^ (A + B)))
  refine ⟨_, hX4, ?_, ?_⟩
  · have : 2 ^ (A + B) ≤ 2 ^ (A + B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (A + B + 1) * (M - c + 1) ≤ 2 ^ (A + B + 1) * 2 ^ (b + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h6 : 2 ^ (A + B + 1) * 2 ^ (b + 1) = 2 ^ (A + B + b + 2) := by rw [← pow_add]; ring_nf
    have : 2 ^ (B + b) ≤ 2 ^ (A + B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  · obtain ⟨k, hk⟩ := hd
    have hdef := Int.emod_def s h
    have hcast : ((a + 2 * c : ℕ) : ℤ) = v := by exact_mod_cast he
    refine ⟨-(s / h) - 2 * c * k, ?_⟩
    push_cast [Nat.cast_sub hcle] at hcast ⊢
    rw [hs] at hdef
    have e1 : (2 : ℤ) ^ (A + 1) = 2 * 2 ^ A := by ring
    have e2 : (2 : ℤ) ^ (B + 1) = 2 * 2 ^ B := by ring
    have e3 : (2 : ℤ) ^ (A + B + 1) = 2 * 2 ^ A * 2 ^ B := by ring
    rw [e1, e2, e3] at *
    linear_combination hcast + hv + hdef - 2 * (c : ℤ) * hk

/-- **Two resonant factors.**  `h = d e ≤ 2^b`, `d ∣ 2^T - 1`, `e ∣ 2^U - 1`. -/
theorem cover_of_two (d e T U b : ℕ) (hT : 0 < T) (hU : 0 < U) (hdT : (d : ℤ) ∣ 2 ^ T - 1)
    (heU : (e : ℤ) ∣ 2 ^ U - 1) (hb : d * e ≤ 2 ^ b) (hb1 : 1 ≤ b) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (4 * b + 2 * T + U + 5) ∧ ((d * e : ℕ) : ℤ) ∣ (F : ℤ) - r := by
  set A := T * ((b + 1) / T + 1) with hAdef
  have hA1 : b + 1 < A := Nat.lt_mul_div_succ _ hT
  have hA2 : A ≤ b + 1 + T := by
    have := Nat.mul_div_le (b + 1) T
    rw [hAdef, mul_add, mul_one]; omega
  set B := U * ((A + b + 1) / U + 1) with hBdef
  have hB1 : A + b + 1 < B := Nat.lt_mul_div_succ _ hU
  have hB2 : B ≤ A + b + 1 + U := by
    have := Nat.mul_div_le (A + b + 1) U
    rw [hBdef, mul_add, mul_one]; omega
  have hdA : (d : ℤ) ∣ 2 ^ A - 1 := by
    refine dvd_trans hdT ?_
    rw [hAdef, pow_mul]
    simpa using sub_one_dvd_pow_sub_one ((2 : ℤ) ^ T) ((b + 1) / T + 1)
  have heB : (e : ℤ) ∣ 2 ^ B - 1 := by
    refine dvd_trans heU ?_
    rw [hBdef, pow_mul]
    simpa using sub_one_dvd_pow_sub_one ((2 : ℤ) ^ U) ((A + b + 1) / U + 1)
  obtain ⟨F, hF, hl, hdv⟩ := two_factor (d * e) A B b hb1 (by omega) (by omega) hb
    (by push_cast; exact mul_dvd_mul hdA heB) r
  exact ⟨F, hF, lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) (by omega)), hdv⟩

/-- `2^t - 1 ∣ 2^n - 1` forces `t ∣ n`. -/
theorem dvd_of_mersenne_dvd {t n : ℕ} (ht : 0 < t) (h : 2 ^ t - 1 ∣ 2 ^ n - 1) : t ∣ n := by
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 t n
  have h1 : 2 ^ t - 1 ∣ 2 ^ Nat.gcd t n - 1 := by
    rw [← hg]; exact Nat.dvd_gcd dvd_rfl h
  have hgpos : 0 < Nat.gcd t n := Nat.gcd_pos_of_pos_left _ ht
  have h2 : 0 < 2 ^ Nat.gcd t n - 1 := by
    have : 2 ≤ 2 ^ Nat.gcd t n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.gcd t n := Nat.pow_le_pow_right (by norm_num) hgpos
    omega
  have h3 := Nat.le_of_dvd h2 h1
  have h4 : 2 ^ t ≤ 2 ^ Nat.gcd t n := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have h5 : t ≤ Nat.gcd t n := (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  have h6 : Nat.gcd t n = t := le_antisymm (Nat.gcd_le_left _ ht) h5
  rw [← h6]; exact Nat.gcd_dvd_right t n

/-- **Unbounded combined order.**  `h_t = (2^t - 1)(2^(t+1) - 1) ∣ 2^n - 1` forces
`t (t+1) ∣ n`, while `h_t < 2^(2t+1)`. -/
theorem order_example (t n : ℕ) (ht : 0 < t)
    (h : (2 ^ t - 1) * (2 ^ (t + 1) - 1) ∣ 2 ^ n - 1) :
    t * (t + 1) ∣ n ∧ (2 ^ t - 1) * (2 ^ (t + 1) - 1) < 2 ^ (2 * t + 1) := by
  refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp)
    (dvd_of_mersenne_dvd ht (dvd_trans (dvd_mul_right _ _) h))
    (dvd_of_mersenne_dvd (by omega) (dvd_trans (dvd_mul_left _ _) h)), ?_⟩
  have h1 : 2 ^ t - 1 < 2 ^ t := Nat.sub_lt Nat.one_le_two_pow (by norm_num)
  have h2 : 2 ^ (t + 1) - 1 < 2 ^ (t + 1) := Nat.sub_lt Nat.one_le_two_pow (by norm_num)
  calc (2 ^ t - 1) * (2 ^ (t + 1) - 1) < 2 ^ t * 2 ^ (t + 1) :=
        Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (2 * t + 1) := by rw [← pow_add]; ring_nf

end NormalNumbers.SqrtTwoRoutes.TwoFactorGrid
