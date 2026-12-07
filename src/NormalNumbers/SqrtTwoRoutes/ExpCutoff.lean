/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpDyadicFreq
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e` at an arbitrary Taylor cutoff `j`

Read `../../../MAZE.md` (row "Dyadic roots of e: word frequencies on contiguous digit windows").

`ExpDyadic` reads the digits of `exp (2^-L)` through the Taylor cutoff `j = 3^H`.  This file
frees the cutoff: for any `j ≤ 3^H`,

* `numer q j = j! q^j T_j(1/q)` (`numer_real`), by the recursion
  `numer q (j+1) = 1 + (j+1) q numer q j`;
* for **even** `L`, `numer (2^L) j` is prime to `3` for **every** `j` (`numer_even_coprime`: the
  residues cycle `1, 2, 2` in `j mod 3` since `2^L ≡ 1 mod 3`);
* `m j ∣ 4^(nE j H) - 1` for the part `m j` of `j!` prime to `6` (`m_dvd`), and the 3-adic grid
  (`grid`) with mesh `1/G`, `G = 3^(a j - H - 1)`, `a j = v₃ (j!)`;
* the shadow (`shadow`): at position `jL + s + v` the digits read `2^v numer / F` (`F` the odd
  part of `j!`) with error `≤ 2^(s + v + 1 - L)`.

These feed `ExpPrefix`, the prefix-frequency theorem for even `L`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpCutoff

open Finset NormalNumbers.SqrtTwoRoutes.ExpDyadic

/-! ## The Taylor numerator -/

/-- `numer q j = j! q^j T_j(1/q)`, by the recursion `numer q (j+1) = 1 + (j+1) q numer q j`. -/
def numer (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 1 + (j + 1) * q * numer q j

theorem numer_real (q : ℕ) (hq : 0 < q) (j : ℕ) :
    (numer q j : ℝ) = j.factorial * (q : ℝ) ^ j *
      ∑ i ∈ range (j + 1), (1 / (q : ℝ)) ^ i / i.factorial := by
  induction j with
  | zero => simp [numer]
  | succ j ih =>
    rw [numer, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ,
      sum_range_succ _ (j + 1), ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_add]
    have h : ((j : ℝ) + 1) * j.factorial * (q : ℝ) ^ (j + 1) *
        ((1 / (q : ℝ)) ^ (j + 1) / (((j : ℝ) + 1) * j.factorial)) = 1 := by
      have hq' : (q : ℝ) ≠ 0 := by positivity
      have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
      rw [div_pow, one_pow]
      field_simp
    rw [h, pow_succ]
    ring

theorem numer_mod_three {q : ℕ} (hq : q % 3 = 1) (j : ℕ) :
    numer q j % 3 = if j % 3 = 0 then 1 else 2 := by
  induction j with
  | zero => simp [numer]
  | succ j ih =>
    rw [numer, Nat.add_mod, Nat.mul_mod, Nat.mul_mod (j + 1) q, hq, ih]
    have h := Nat.mod_lt j (by decide : 0 < 3)
    interval_cases hrem : j % 3 <;> simp [hrem, Nat.add_mod j 1]

/-- **Even `L`: every Taylor numerator is a `3`-adic unit.** -/
theorem numer_even_coprime (j L : ℕ) (he : Even L) : Nat.Coprime (numer (2 ^ L) j) 3 := by
  obtain ⟨l, hl⟩ := he
  have hq : 2 ^ L % 3 = 1 := by
    rw [hl, ← two_mul, pow_mul]
    have h := (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow l
    simpa only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)] using h
  have hr := numer_mod_three hq j
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  split_ifs at hr <;> omega

/-! ## The arithmetic of the cutoff `j` -/

/-- `Q j`, the `3`-free part of `j!`. -/
def Q (j : ℕ) : ℕ := j.factorial / 3 ^ j.factorial.factorization 3

/-- `m j`, the part of `j!` prime to `6`. -/
def m (j : ℕ) : ℕ := Q j / 2 ^ (Q j).factorization 2

/-- `a j = v₃ (j!)`. -/
def a (j : ℕ) : ℕ := j.factorial.factorization 3

/-- `s j = v₂ (j!)`. -/
def s (j : ℕ) : ℕ := (Q j).factorization 2

/-- The odd part `F = 3^a m` of `j!`. -/
def F (j : ℕ) : ℕ := 3 ^ a j * m j

/-- The exponent `n` with `g = 4^n`: `n = Q j · 3^H`, so `v₃ n = H`. -/
def nE (j H : ℕ) : ℕ := Q j * 3 ^ H

theorem Q_ne (j : ℕ) : Q j ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 3 (Nat.factorial_ne_zero j))

theorem m_ne (j : ℕ) : m j ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 2 (Q_ne j))

theorem coprime_Q_three (j : ℕ) : Nat.Coprime (Q j) 3 :=
  (Nat.coprime_ordCompl Nat.prime_three (Nat.factorial_ne_zero j)).symm

theorem fact_eq (j : ℕ) : j.factorial = 3 ^ a j * Q j :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem Q_eq (j : ℕ) : Q j = 2 ^ s j * m j :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem fact_eq_F (j : ℕ) : j.factorial = 2 ^ s j * F j := by
  rw [fact_eq j, Q_eq j, F]; ring

theorem m_factorization (j : ℕ) :
    (m j).factorization = ((j.factorial).factorization.erase 3).erase 2 := by
  rw [m, Nat.factorization_ordCompl, Q, Nat.factorization_ordCompl]

theorem m_coprime_three (j : ℕ) : Nat.Coprime (m j) 3 := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.Coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three,
    Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (m_ne j), m_factorization,
    Finsupp.erase_ne (by norm_num), Finsupp.erase_same]
  omega

theorem nE_ne (j H : ℕ) : nE j H ≠ 0 := mul_ne_zero (Q_ne j) (by positivity)

theorem padic_nE (j H : ℕ) : padicValNat 3 (nE j H) = H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [nE, padicValNat.mul (Q_ne j) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd]
  · simp
  · intro h
    have := Nat.Coprime.coprime_dvd_right h (coprime_Q_three j).symm
    norm_num at this

/-- Every prime-power divisor of `j!` prime to `6` divides `4^n - 1`, once `j ≤ 3^H`. -/
theorem prime_pow_dvd (j H p e : ℕ) (hjH : j ≤ 3 ^ H) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (he : 1 ≤ e) (hpe : p ^ e ∣ j.factorial) : p ^ e ∣ 4 ^ nE j H - 1 := by
  have hp1 : 2 ≤ p := hp.two_le
  have hpj : p ≤ j := (hp.dvd_factorial).1 (dvd_trans (dvd_pow_self p (by omega)) hpe)
  have hcop3 : ∀ k, Nat.Coprime k 3 → Nat.Coprime k (3 ^ a j) := fun k hk => hk.pow_right _
  have hp3c : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 hp3
  have hpeQ : p ^ e ∣ Q j := by
    have := hpe; rw [fact_eq j] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcop3 _ (hp3c.pow_left e)) this
  set v := (p - 1).factorization 3
  set w := (p - 1) / 3 ^ v
  have hp1w : p - 1 = 3 ^ v * w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hw3 : Nat.Coprime w 3 := (Nat.coprime_ordCompl Nat.prime_three (by omega)).symm
  have hpN : p - 1 ∣ j.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hwQ : w ∣ Q j := by
    have : w ∣ j.factorial := dvd_trans (Nat.ordCompl_dvd _ _) hpN
    rw [fact_eq j] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcop3 _ hw3) this
  have hcpp1 : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right (m := 1) (n := p) (by omega)).2 (Nat.coprime_one_right p)
  have hcpw : Nat.Coprime (p ^ (e - 1)) w :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd _ _) hcpp1)
  have hpwQ : p ^ (e - 1) * w ∣ Q j :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcpw
      (dvd_trans (pow_dvd_pow p (by omega)) hpeQ) hwQ
  have hvH : v ≤ H := by
    have h1 : 3 ^ v ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have h2 : 3 ^ v < 3 ^ (H + 1) := by
      calc 3 ^ v ≤ p - 1 := h1
        _ < 3 ^ H := by omega
        _ < 3 ^ (H + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 h2
    omega
  have htot : (p ^ e).totient ∣ nE j H := by
    rw [Nat.totient_prime_pow hp (by omega), hp1w, nE,
      show p ^ (e - 1) * (3 ^ v * w) = (p ^ (e - 1) * w) * 3 ^ v by ring]
    exact mul_dvd_mul hpwQ (pow_dvd_pow 3 hvH)
  have h4 : Nat.Coprime 4 (p ^ e) := by
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (this.pow 2 e)
  have hmod := Nat.ModEq.pow_totient h4
  obtain ⟨k, hk⟩ := htot
  have : 4 ^ nE j H ≡ 1 [MOD p ^ e] := by
    rw [hk, pow_mul]; simpa using hmod.pow k
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 this.symm

/-- **The part of `j!` prime to `6` divides `4^n - 1`** (`j ≤ 3^H`). -/
theorem m_dvd (j H : ℕ) (hjH : j ≤ 3 ^ H) : m j ∣ 4 ^ nE j H - 1 := by
  have hne : 4 ^ nE j H - 1 ≠ 0 := by
    have : 4 ≤ 4 ^ nE j H := Nat.le_self_pow (nE_ne j H) 4
    omega
  rw [← Nat.factorization_le_iff_dvd (m_ne j) hne, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2; rw [m_factorization, Finsupp.erase_same]; exact Nat.zero_le _
    by_cases h3 : p = 3
    · subst h3; rw [m_factorization, Finsupp.erase_ne (by norm_num), Finsupp.erase_same]
      exact Nat.zero_le _
    set e := (m j).factorization p
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    have hpe : p ^ e ∣ j.factorial := by
      have h1 : p ^ e ∣ m j := Nat.ordProj_dvd _ _
      have h2 : m j ∣ j.factorial := by
        rw [fact_eq j, Q_eq j]
        exact ⟨3 ^ a j * 2 ^ s j, by ring⟩
      exact dvd_trans h1 h2
    exact (hp.pow_dvd_iff_le_factorization hne).1 (prime_pow_dvd j H p e hjH hp h2 h3 h0 hpe)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **The grid at cutoff `j`.** -/
theorem grid (j H : ℕ) (hjH : j ≤ 3 ^ H) (hb : H + 1 ≤ a j) (P : ℕ) (hP : Nat.Coprime P 3)
    (i : ℕ) (hi : i < 3 ^ (a j - (H + 1))) :
    ∃ t, t < 3 ^ (a j - (H + 1)) ∧ (4 ^ nE j H) ^ t * P % F j
      = P % (3 ^ (H + 1) * m j) + i * (3 ^ (H + 1) * m j) := by
  obtain ⟨h1, h2⟩ := four_pow_order (nE j H) H (a j) (nE_ne j H) (padic_nE j H)
  have hm1 : 4 ^ nE j H ≡ 1 [MOD m j] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).2 (m_dvd j H hjH)).symm
  have hcop : Nat.Coprime (3 ^ (H + 1)) (m j) := ((m_coprime_three j).symm.pow_left _)
  exact grid_hit (a j) (H + 1) (m j) (4 ^ nE j H) P (Nat.pos_of_ne_zero (m_ne j)) hb
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, hm1⟩) h2
    (Nat.Coprime.pow_left _ (by norm_num)) hP i hi

/-! ## The Taylor shadow at cutoff `j` -/

/-- At position `jL + s + v` the digits of `exp (2^-L)` read `2^v numer / F`, up to an error
`≤ 2^(s + v + 1 - L)`. -/
theorem shadow (j L v : ℕ) :
    ∃ err : ℝ, 0 ≤ err ∧ err ≤ 2 * 2 ^ (s j + v) / 2 ^ L ∧
      Real.exp (1 / 2 ^ L) * 2 ^ (j * L + s j + v)
        = ((2 ^ v * numer (2 ^ L) j : ℕ) : ℝ) / F j + err := by
  set T := ∑ i ∈ range (j + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial
  obtain ⟨h0, h1⟩ := tail_bounds j L
  set τ := Real.exp (1 / 2 ^ L) - T
  refine ⟨2 ^ (j * L + s j + v) * τ, by positivity, ?_, ?_⟩
  · have hk : (2 : ℝ) ^ (j * L + s j + v) * (1 / (2 : ℝ) ^ L) ^ (j + 1)
        = 2 ^ (s j + v) / 2 ^ L := by
      rw [div_pow, one_pow, ← pow_mul,
        show L * (j + 1) = j * L + L by ring, pow_add (2 : ℝ) (j * L) L,
        show j * L + s j + v = j * L + (s j + v) by ring, pow_add]
      field_simp
    calc 2 ^ (j * L + s j + v) * τ
        ≤ 2 ^ (j * L + s j + v) * (2 * (1 / (2 : ℝ) ^ L) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * 2 ^ (s j + v) / 2 ^ L := by rw [mul_left_comm, hk]; ring
  · have hF : (F j : ℝ) ≠ 0 := by
      have : F j ≠ 0 := by rw [F]; exact mul_ne_zero (by positivity) (m_ne j)
      exact_mod_cast this
    have hN : (j.factorial : ℝ) = 2 ^ s j * F j := by exact_mod_cast fact_eq_F j
    have hP := numer_real (2 ^ L) (by positivity) j
    have hTe : T = (numer (2 ^ L) j : ℝ) / (2 ^ s j * F j) / 2 ^ (j * L) := by
      rw [hP, ← hN]; push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      rw [← pow_mul, mul_comm L j]
      field_simp
      rfl
    have hx : Real.exp (1 / 2 ^ L) = T + τ := by ring
    rw [hx, add_mul, hTe]
    congr 1
    · push_cast
      rw [show j * L + s j + v = j * L + s j + v by rfl, pow_add, pow_add]
      field_simp
    · ring

end NormalNumbers.SqrtTwoRoutes.ExpCutoff
