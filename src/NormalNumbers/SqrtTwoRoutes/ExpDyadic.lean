/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadCatalanWords
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e`: the 3-adic grid of a Taylor shadow

Read `../../../MAZE.md` (row "Universal quadratic first-hit (tail height)").

**POSITIVE** (`exp_dyadic_words`): every finite binary word occurs in
the binary expansion of `exp (2^-L)` for **every** sufficiently large `L`; `exp_words_at` is the
version with an explicit cutoff `3^H`, an explicit `L` threshold and a position bound.  Nothing is
claimed for `e` itself or for a single fixed `L`.

The Taylor shadow: `2^(jL) T_j(2^-L) = P / j!` with `P ≡ unit (mod 3)` (`PL_real`,
`PL_mod_three`); the tail is `≤ 2 (2^-L)^(j+1)` (`tail_bounds`); at position `jL + s + 2 nE t` the
digits read `4^(nE t) P / F`, `F` the odd part of `j!` (`shadow`).

* `grid_hit` (abstract orbit lemma, parameterized by the exact order): if `g ≡ 1 mod 3^b m`, no
  `0 < Δ < 3^(a-b)` has `g^Δ ≡ 1 mod 3^a`, and `3 ∤ P`, then the residues `g^t P mod 3^a m`,
  `t < 3^(a-b)`, are exactly the progression `P mod 3^b m + i · 3^b m`, `i < 3^(a-b)`: after
  dividing by `3^a m`, a translated grid of mesh `3^-(a-b)`.
* `four_pow_order` (LTE, `padicValNat.pow_sub_pow`): for `g = 4^n` with `v₃ n = h`, the exact-order
  hypothesis holds with `b = h + 1`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpDyadic

open Finset

/-! ## The abstract orbit grid -/

/-- **Orbit grid.**  The orbit `g^t P` modulo `F = 3^a m` fills the whole residue class of `P`
modulo `d = 3^b m`. -/
theorem grid_hit (a b m g P : ℕ) (hm : 0 < m) (hba : b ≤ a)
    (hg : g ≡ 1 [MOD 3 ^ b * m]) (hord : ∀ Δ, 0 < Δ → Δ < 3 ^ (a - b) → ¬ g ^ Δ ≡ 1 [MOD 3 ^ a])
    (hg3 : Nat.Coprime g 3) (hP3 : Nat.Coprime P 3) (i : ℕ) (hi : i < 3 ^ (a - b)) :
    ∃ t, t < 3 ^ (a - b) ∧ g ^ t * P % (3 ^ a * m) = P % (3 ^ b * m) + i * (3 ^ b * m) := by
  classical
  set n := 3 ^ (a - b) with hn
  set d := 3 ^ b * m with hd
  set F := 3 ^ a * m with hF
  have hFd : F = n * d := by
    rw [hF, hn, hd, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
  have hd0 : 0 < d := by positivity
  have hn0 : 0 < n := by positivity
  -- each residue is `≡ P (mod d)`
  have hres : ∀ t, g ^ t * P % F % d = P % d := by
    intro t
    have h1 : g ^ t * P % F % d = g ^ t * P % d :=
      Nat.mod_mod_of_dvd _ (by rw [hFd]; exact Dvd.intro_left n rfl)
    rw [h1]
    have : g ^ t ≡ 1 [MOD d] := by simpa using hg.pow t
    have h2 : g ^ t * P ≡ 1 * P [MOD d] := this.mul_right P
    rw [one_mul] at h2; exact h2
  -- the index map
  let f : Fin n → Fin n := fun t => ⟨g ^ (t : ℕ) * P % F / d, by
    rw [Nat.div_lt_iff_lt_mul hd0, ← hFd]; exact Nat.mod_lt _ (by rw [hFd]; positivity)⟩
  have hinj : Function.Injective f := by
    intro t t' htt
    simp only [f, Fin.mk.injEq] at htt
    have hr : g ^ (t : ℕ) * P % F = g ^ (t' : ℕ) * P % F := by
      rw [← Nat.mod_add_div (g ^ (t : ℕ) * P % F) d, ← Nat.mod_add_div (g ^ (t' : ℕ) * P % F) d,
        hres, hres, htt]
    -- reduce mod `3^a`
    have h3a : g ^ (t : ℕ) * P ≡ g ^ (t' : ℕ) * P [MOD 3 ^ a] :=
      (Nat.ModEq.of_mul_right m (show g ^ (t : ℕ) * P ≡ g ^ (t' : ℕ) * P [MOD F] from hr))
    have hcop : ∀ k, Nat.Coprime (g ^ k * P) (3 ^ a) := fun k =>
      Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hg3) hP3)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · -- `t < t'`
      have e : g ^ (t' : ℕ) * P = g ^ (t : ℕ) * P * g ^ ((t' : ℕ) - t) := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e] at h3a
      have := Nat.ModEq.cancel_left_of_coprime (c := g ^ (t : ℕ) * P)
        (by rw [Nat.gcd_comm]; exact (hcop t)) (show g ^ (t : ℕ) * P * 1 ≡
          g ^ (t : ℕ) * P * g ^ ((t' : ℕ) - t) [MOD 3 ^ a] by simpa using h3a)
      exact hord _ (by omega) (by have := t'.isLt; omega) this.symm
    · have e : g ^ (t : ℕ) * P = g ^ (t' : ℕ) * P * g ^ ((t : ℕ) - t') := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e] at h3a
      have := Nat.ModEq.cancel_left_of_coprime (c := g ^ (t' : ℕ) * P)
        (by rw [Nat.gcd_comm]; exact (hcop t')) (show g ^ (t' : ℕ) * P * 1 ≡
          g ^ (t' : ℕ) * P * g ^ ((t : ℕ) - t') [MOD 3 ^ a] by simpa using h3a.symm)
      exact hord _ (by omega) (by have := t.isLt; omega) this.symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hinj
  obtain ⟨t, ht⟩ := hsurj ⟨i, hi⟩
  refine ⟨t, t.isLt, ?_⟩
  have hq : g ^ (t : ℕ) * P % F / d = i := by
    have := congrArg Fin.val ht; simpa [f] using this
  rw [← Nat.mod_add_div (g ^ (t : ℕ) * P % F) d, hres, hq, mul_comm d i]

/-! ## LTE: the exact order of `4^n` modulo powers of `3` -/

theorem padic_four_pow (n : ℕ) (hn : n ≠ 0) :
    padicValNat 3 (4 ^ n - 1) = 1 + padicValNat 3 n := by
  have := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (hp := ⟨Nat.prime_three⟩)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hn
  simpa using this

/-- **Exact order.**  If `v₃ n = h` then `4^n ≡ 1 mod 3^(h+1)` and, for `a ≥ h + 1`, no
`0 < Δ < 3^(a-h-1)` has `4^(nΔ) ≡ 1 mod 3^a`. -/
theorem four_pow_order (n h a : ℕ) (hn : n ≠ 0) (hh : padicValNat 3 n = h) :
    4 ^ n ≡ 1 [MOD 3 ^ (h + 1)] ∧
      ∀ Δ, 0 < Δ → Δ < 3 ^ (a - (h + 1)) → ¬ (4 ^ n) ^ Δ ≡ 1 [MOD 3 ^ a] := by
  have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨?_, fun Δ hΔ hΔn hmod => ?_⟩
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]
    have hne : 4 ^ n - 1 ≠ 0 := by
      have : 4 ≤ 4 ^ n := Nat.le_self_pow hn 4
      omega
    rw [padicValNat_dvd_iff_le hne, padic_four_pow n hn, hh]
    omega
  · have hpow : (4 ^ n) ^ Δ = 4 ^ (n * Δ) := by rw [← pow_mul]
    rw [hpow, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))] at hmod
    have hnD : n * Δ ≠ 0 := by positivity
    have hne : 4 ^ (n * Δ) - 1 ≠ 0 := by
      have : 4 ≤ 4 ^ (n * Δ) := Nat.le_self_pow hnD 4
      omega
    rw [padicValNat_dvd_iff_le hne, padic_four_pow _ hnD,
      padicValNat.mul hn (by omega), hh] at hmod
    -- so `3^(a-h-1) ∣ Δ`
    have hdv : 3 ^ (a - (h + 1)) ∣ Δ := by
      rw [padicValNat_dvd_iff_le (by omega)]; omega
    exact absurd (Nat.le_of_dvd hΔ hdv) (by omega)

/-! ## The arithmetic of the cutoff `j = 3^H` -/

/-- `N = (3^H)!`. -/
def N (H : ℕ) : ℕ := (3 ^ H).factorial

/-- `Q = N / 3^(v₃ N)`, the `3`-free part. -/
def Q (H : ℕ) : ℕ := N H / 3 ^ (N H).factorization 3

/-- `m = Q / 2^(v₂ Q)`, the part of `N` prime to `6`. -/
def m (H : ℕ) : ℕ := Q H / 2 ^ (Q H).factorization 2

/-- The exponent `n` with `g = 4^n = 2^(2n)`: `n = Q · 3^H`, so `v₃ n = H`. -/
def nE (H : ℕ) : ℕ := Q H * 3 ^ H

theorem N_ne (H : ℕ) : N H ≠ 0 := Nat.factorial_ne_zero _

theorem Q_ne (H : ℕ) : Q H ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 3 (N_ne H))

theorem m_ne (H : ℕ) : m H ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 2 (Q_ne H))

theorem coprime_Q_three (H : ℕ) : Nat.Coprime (Q H) 3 :=
  (Nat.coprime_ordCompl Nat.prime_three (N_ne H)).symm

theorem N_eq (H : ℕ) : N H = 3 ^ (N H).factorization 3 * Q H :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem Q_eq (H : ℕ) : Q H = 2 ^ (Q H).factorization 2 * m H :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem m_factorization (H : ℕ) :
    (m H).factorization = ((N H).factorization.erase 3).erase 2 := by
  rw [m, Nat.factorization_ordCompl, Q, Nat.factorization_ordCompl]

theorem padic_nE (H : ℕ) : padicValNat 3 (nE H) = H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [nE, padicValNat.mul (Q_ne H) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd]
  · simp
  · intro h
    have := Nat.Coprime.coprime_dvd_right h (coprime_Q_three H).symm
    norm_num at this

/-- Every prime-power divisor of `N` prime to `6` divides `4^n - 1`. -/
theorem prime_pow_dvd (H p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (he : 1 ≤ e)
    (hpe : p ^ e ∣ N H) : p ^ e ∣ 4 ^ nE H - 1 := by
  have hp1 : 2 ≤ p := hp.two_le
  -- `p ≤ 3^H`
  have hpj : p ≤ 3 ^ H :=
    (hp.dvd_factorial).1 (dvd_trans (dvd_pow_self p (by omega)) hpe)
  set a := (N H).factorization 3
  have hcop3 : ∀ k, Nat.Coprime k 3 → Nat.Coprime k (3 ^ a) := fun k hk => hk.pow_right a
  have hp3c : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 hp3
  -- `p^e ∣ Q`
  have hpeQ : p ^ e ∣ Q H := by
    have := hpe; rw [N_eq H] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcop3 _ (hp3c.pow_left e)) this
  -- `p - 1 = 3^v w`
  set v := (p - 1).factorization 3
  set w := (p - 1) / 3 ^ v
  have hp1w : p - 1 = 3 ^ v * w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hw3 : Nat.Coprime w 3 := (Nat.coprime_ordCompl Nat.prime_three (by omega)).symm
  have hpN : p - 1 ∣ N H := Nat.dvd_factorial (by omega) (by omega)
  have hwQ : w ∣ Q H := by
    have : w ∣ N H := dvd_trans (Nat.ordCompl_dvd _ _) hpN
    rw [N_eq H] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcop3 _ hw3) this
  have hcpp1 : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right (m := 1) (n := p) (by omega)).2 (Nat.coprime_one_right p)
  have hcpw : Nat.Coprime (p ^ (e - 1)) w :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd _ _) hcpp1)
  have hpwQ : p ^ (e - 1) * w ∣ Q H :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcpw
      (dvd_trans (pow_dvd_pow p (by omega)) hpeQ) hwQ
  -- `v < H`
  have hvH : v ≤ H := by
    have h1 : 3 ^ v ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have h2 : 3 ^ v < 3 ^ (H + 1) := by
      calc 3 ^ v ≤ p - 1 := h1
        _ < 3 ^ H := by omega
        _ < 3 ^ (H + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 h2
    omega
  -- `φ(p^e) ∣ n`
  have htot : (p ^ e).totient ∣ nE H := by
    rw [Nat.totient_prime_pow hp (by omega), hp1w, nE,
      show p ^ (e - 1) * (3 ^ v * w) = (p ^ (e - 1) * w) * 3 ^ v by ring]
    exact mul_dvd_mul hpwQ (pow_dvd_pow 3 hvH)
  have h4 : Nat.Coprime 4 (p ^ e) := by
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (this.pow 2 e)
  have hmod := Nat.ModEq.pow_totient h4
  obtain ⟨k, hk⟩ := htot
  have : 4 ^ nE H ≡ 1 [MOD p ^ e] := by
    rw [hk, pow_mul]; simpa using hmod.pow k
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 this.symm

/-- **The part of `(3^H)!` prime to `6` divides `4^n - 1`.** -/
theorem m_dvd (H : ℕ) : m H ∣ 4 ^ nE H - 1 := by
  have hne : 4 ^ nE H - 1 ≠ 0 := by
    have : 4 ≤ 4 ^ nE H := Nat.le_self_pow (by
      rw [nE]; exact mul_ne_zero (Q_ne H) (by positivity)) 4
    omega
  rw [← Nat.factorization_le_iff_dvd (m_ne H) hne, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2; rw [m_factorization, Finsupp.erase_same]; exact Nat.zero_le _
    by_cases h3 : p = 3
    · subst h3; rw [m_factorization, Finsupp.erase_ne (by norm_num), Finsupp.erase_same]
      exact Nat.zero_le _
    set e := (m H).factorization p
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    have hpe : p ^ e ∣ N H := by
      have h1 : p ^ e ∣ m H := Nat.ordProj_dvd _ _
      have h2 : m H ∣ N H := by
        rw [N_eq H, Q_eq H]
        exact ⟨3 ^ (N H).factorization 3 * 2 ^ (Q H).factorization 2, by ring⟩
      exact dvd_trans h1 h2
    exact (hp.pow_dvd_iff_le_factorization hne).1 (prime_pow_dvd H p e hp h2 h3 h0 hpe)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## The grid for the cutoff `3^H` -/

/-- `a = v₃ ((3^H)!)`. -/
def aH (H : ℕ) : ℕ := (N H).factorization 3

/-- `s = v₂ ((3^H)!)`. -/
def sH (H : ℕ) : ℕ := (Q H).factorization 2

/-- The odd part `F = 3^a m` of `(3^H)!`. -/
def F (H : ℕ) : ℕ := 3 ^ aH H * m H

theorem N_eq_F (H : ℕ) : N H = 2 ^ sH H * F H := by
  rw [N_eq H, Q_eq H, F, aH, sH]; ring

theorem m_coprime_three (H : ℕ) : Nat.Coprime (m H) 3 := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.Coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three,
    Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (m_ne H), m_factorization,
    Finsupp.erase_ne (by norm_num), Finsupp.erase_same]
  omega

theorem nE_ne (H : ℕ) : nE H ≠ 0 := mul_ne_zero (Q_ne H) (by positivity)

/-- **The grid at cutoff `3^H`.** -/
theorem grid_exp (H : ℕ) (hb : H + 1 ≤ aH H) (P : ℕ) (hP : Nat.Coprime P 3) (i : ℕ)
    (hi : i < 3 ^ (aH H - (H + 1))) :
    ∃ t, t < 3 ^ (aH H - (H + 1)) ∧ (4 ^ nE H) ^ t * P % F H
      = P % (3 ^ (H + 1) * m H) + i * (3 ^ (H + 1) * m H) := by
  obtain ⟨h1, h2⟩ := four_pow_order (nE H) H (aH H) (nE_ne H) (padic_nE H)
  have hm1 : 4 ^ nE H ≡ 1 [MOD m H] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).2 (m_dvd H)).symm
  have hcop : Nat.Coprime (3 ^ (H + 1)) (m H) := ((m_coprime_three H).symm.pow_left _)
  exact grid_hit (aH H) (H + 1) (m H) (4 ^ nE H) P (Nat.pos_of_ne_zero (m_ne H)) hb
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, hm1⟩) h2
    (Nat.Coprime.pow_left _ (by norm_num)) hP i hi

/-! ## The Taylor shadow -/

/-- `P = Σ_{i ≤ j} (j!/i!) 2^((j-i)L)`, `j = 3^H`. -/
def PL (H L : ℕ) : ℕ :=
  ∑ i ∈ range (3 ^ H + 1), (3 ^ H).factorial / i.factorial * 2 ^ ((3 ^ H - i) * L)

theorem PL_real (H L : ℕ) :
    (PL H L : ℝ) / N H = (2 : ℝ) ^ (3 ^ H * L) *
      ∑ i ∈ range (3 ^ H + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial := by
  rw [PL, N, Nat.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hdv : i.factorial ∣ (3 ^ H).factorial := Nat.factorial_dvd_factorial (by omega)
  rw [Nat.cast_mul, Nat.cast_div hdv (by positivity)]
  have e : (2 : ℝ) ^ (3 ^ H * L) = 2 ^ ((3 ^ H - i) * L) * 2 ^ (i * L) := by
    rw [← pow_add]; congr 1; rw [← add_mul, Nat.sub_add_cancel (by omega)]
  rw [e, div_pow, one_pow, ← pow_mul, mul_comm L i]
  push_cast
  field_simp

theorem PL_mod_three (H L : ℕ) (hH : 1 ≤ H) : Nat.Coprime (PL H L) 3 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  rw [PL, sum_range_succ, Nat.sub_self, zero_mul, pow_zero, mul_one,
    Nat.div_self (Nat.factorial_pos _)]
  have h3 : 3 ∣ ∑ i ∈ range (3 ^ H), (3 ^ H).factorial / i.factorial * 2 ^ ((3 ^ H - i) * L) := by
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    refine Dvd.dvd.mul_right ?_ _
    have hj : (3 ^ H).factorial = 3 ^ H * (3 ^ H - 1).factorial := by
      conv_lhs => rw [show 3 ^ H = (3 ^ H - 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
    rw [hj, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
    exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
  intro h
  have := (Nat.dvd_add_right h3).1 h
  norm_num at this

/-- Taylor remainder for `z = 2^-L`: `0 ≤ exp z - T_j(z) ≤ 2 z^(j+1)`. -/
theorem tail_bounds (j L : ℕ) :
    0 ≤ Real.exp (1 / 2 ^ L) - ∑ i ∈ range (j + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial ∧
      Real.exp (1 / 2 ^ L) - ∑ i ∈ range (j + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial
        ≤ 2 * (1 / (2 : ℝ) ^ L) ^ (j + 1) := by
  have hz0 : (0 : ℝ) ≤ 1 / 2 ^ L := by positivity
  have hz1 : |(1 : ℝ) / 2 ^ L| ≤ 1 := by
    rw [abs_of_nonneg hz0, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  refine ⟨sub_nonneg.2 (Real.sum_le_exp_of_nonneg hz0 _), ?_⟩
  have hb := Real.exp_bound hz1 (n := j + 1) (by omega)
  rw [abs_of_nonneg hz0] at hb
  have hk : ((j + 1).succ : ℝ) / ((j + 1).factorial * (j + 1 : ℕ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (j + 1).factorial := by exact_mod_cast Nat.factorial_pos (j + 1)
    push_cast
    nlinarith
  calc _ ≤ |Real.exp (1 / 2 ^ L) - ∑ i ∈ range (j + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial| :=
        le_abs_self _
    _ ≤ _ := hb
    _ ≤ (1 / (2 : ℝ) ^ L) ^ (j + 1) * 2 := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

/-! ## Assembly -/

/-- Legendre's first term: `v₃ ((3^H)!) ≥ 3^(H-1)`. -/
theorem aH_ge (H : ℕ) (hH : 1 ≤ H) : 3 ^ (H - 1) ≤ aH H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [aH, N, factorization_def_padic _ Nat.prime_three,
    padicValNat_factorial (b := H + 1) (by rw [Nat.log_pow (by norm_num)]; omega)]
  calc 3 ^ (H - 1) = 3 ^ H / 3 ^ 1 := by
        rw [Nat.pow_div (by omega) (by norm_num)]
    _ ≤ ∑ i ∈ Finset.Ico 1 (H + 1), 3 ^ H / 3 ^ i :=
        single_le_sum (f := fun i => 3 ^ H / 3 ^ i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

/-- The Taylor shadow at position `jL + s + 2 nE t`. -/
theorem shadow (H L t : ℕ) :
    ∃ err : ℝ, 0 ≤ err ∧ err ≤ 2 * 2 ^ (sH H + 2 * nE H * t) / 2 ^ L ∧
      Real.exp (1 / 2 ^ L) * 2 ^ (3 ^ H * L + sH H + 2 * nE H * t)
        = (((4 ^ nE H) ^ t * PL H L : ℕ) : ℝ) / F H + err := by
  set T := ∑ i ∈ range (3 ^ H + 1), (1 / (2 : ℝ) ^ L) ^ i / i.factorial
  obtain ⟨h0, h1⟩ := tail_bounds (3 ^ H) L
  set τ := Real.exp (1 / 2 ^ L) - T
  refine ⟨2 ^ (3 ^ H * L + sH H + 2 * nE H * t) * τ, by positivity, ?_, ?_⟩
  · have hk : (2 : ℝ) ^ (3 ^ H * L + sH H + 2 * nE H * t) * (1 / (2 : ℝ) ^ L) ^ (3 ^ H + 1)
        = 2 ^ (sH H + 2 * nE H * t) / 2 ^ L := by
      rw [div_pow, one_pow, ← pow_mul]
      rw [show L * (3 ^ H + 1) = 3 ^ H * L + L by ring, pow_add (2 : ℝ) (3 ^ H * L) L,
        show 3 ^ H * L + sH H + 2 * nE H * t = 3 ^ H * L + (sH H + 2 * nE H * t) by ring,
        pow_add]
      field_simp
    calc 2 ^ (3 ^ H * L + sH H + 2 * nE H * t) * τ
        ≤ 2 ^ (3 ^ H * L + sH H + 2 * nE H * t) * (2 * (1 / (2 : ℝ) ^ L) ^ (3 ^ H + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * 2 ^ (sH H + 2 * nE H * t) / 2 ^ L := by rw [mul_left_comm, hk]; ring
  · have hN : (N H : ℝ) = 2 ^ sH H * F H := by exact_mod_cast N_eq_F H
    have hF : (F H : ℝ) ≠ 0 := by
      have : F H ≠ 0 := by
        rw [F]; exact mul_ne_zero (by positivity) (m_ne H)
      exact_mod_cast this
    have hP := PL_real H L
    rw [hN] at hP
    have hTe : T = (PL H L : ℝ) / (2 ^ sH H * F H) / 2 ^ (3 ^ H * L) := by
      rw [hP, mul_div_cancel_left₀ _ (by positivity)]
    have hx : Real.exp (1 / 2 ^ L) = T + τ := by ring
    rw [hx, add_mul, hTe]
    congr 1
    · push_cast
      have h4 : ((4 : ℝ) ^ nE H) ^ t = 2 ^ (2 * nE H * t) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
      rw [h4]
      rw [show 3 ^ H * L + sH H + 2 * nE H * t = 3 ^ H * L + sH H + (2 * nE H * t) by ring,
        pow_add, pow_add]
      field_simp
    · ring

/-- **POSITIVE (dyadic roots of `e`, parameterized by the cutoff `3^H`).**  If the grid is fine
enough (`H + 1 ≤ v₃ ((3^H)!)` and `2^(|w|+2) ≤ 3^(v₃((3^H)!) - H - 1)`), then for every
`L ≥ s + 2 nE G + |w| + 3` the word `w` occurs in `exp (2^-L)`, starting at some
`n ≤ 3^H L + s + 2 nE G`, `G = 3^(a - H - 1)`. -/
theorem exp_words_at (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (H : ℕ) (hH : 1 ≤ H)
    (hab : H + 1 ≤ aH H) (hnn : 2 ^ (w.length + 2) ≤ 3 ^ (aH H - (H + 1))) (L : ℕ)
    (hL : sH H + 2 * nE H * 3 ^ (aH H - (H + 1)) + w.length + 3 ≤ L) :
    ∃ n, n ≤ 3 ^ H * L + sH H + 2 * nE H * 3 ^ (aH H - (H + 1)) ∧
      OccursAt 2 (Real.exp (1 / 2 ^ L)) w n := by
  set ℓ := w.length
  set c := blockNatVal 2 w
  have hc : c < 2 ^ ℓ := blockNatVal_lt 2 w hw
  set a := aH H
  set b := H + 1
  set nn := 3 ^ (a - b)
  set d := 3 ^ b * m H
  have hFnd : F H = nn * d := by
    rw [F, show d = 3 ^ b * m H from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  have hd0 : 0 < d := Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (m_ne H))
  set P := PL H L
  have hP3 := PL_mod_three H L hH
  set r0 := P % d
  have hr0 : r0 < d := Nat.mod_lt _ hd0
  -- the real target
  have hnnR : (2 : ℝ) ^ (ℓ + 2) ≤ nn := by exact_mod_cast hnn
  have hnn0 : (0 : ℝ) < nn := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hFR : ((F H : ℕ) : ℝ) = nn * d := by exact_mod_cast hFnd
  set lo : ℝ := c / 2 ^ ℓ + 1 / 2 ^ (ℓ + 2)
  have hr0F : (r0 : ℝ) / (nn * d) < 1 / nn := by
    rw [div_lt_div_iff₀ (by positivity) hnn0]
    have : (r0 : ℝ) < d := by exact_mod_cast hr0
    nlinarith
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hinv : 1 / (nn : ℝ) ≤ 1 / 2 ^ (ℓ + 2) := one_div_le_one_div_of_le (by positivity) hnnR
  have hlo0 : 0 ≤ lo - r0 / (nn * d) := by
    have : (0 : ℝ) ≤ c / 2 ^ ℓ := by positivity
    linarith
  set i := ⌈(lo - r0 / (nn * d)) * nn⌉₊
  have hi1 : (lo - r0 / (nn * d)) * nn ≤ i := Nat.le_ceil _
  have hi2 : (i : ℝ) < (lo - r0 / (nn * d)) * nn + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcR : (c : ℝ) + 1 ≤ 2 ^ ℓ := by exact_mod_cast hc
  have hpow : (2 : ℝ) ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; ring
  have hlo1 : lo ≤ 1 - 3 / (4 * 2 ^ ℓ) := by
    simp only [lo]; rw [hpow]
    have : (c : ℝ) / 2 ^ ℓ ≤ 1 - 1 / 2 ^ ℓ := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one h2l]; linarith
    have e : 1 / (4 * (2 : ℝ) ^ ℓ) = 1 / 2 ^ ℓ - 3 / (4 * 2 ^ ℓ) := by field_simp; ring
    linarith
  have hiR : (i : ℝ) < nn := by
    have h4 : 3 ≤ 3 * (nn : ℝ) / (4 * 2 ^ ℓ) := by
      rw [le_div_iff₀ (by positivity)]; rw [hpow] at hnnR; linarith
    have : (lo - r0 / (nn * d)) * nn ≤ (nn : ℝ) - 3 * (nn : ℝ) / (4 * 2 ^ ℓ) := by
      have hpos : (0 : ℝ) ≤ r0 / (nn * d) := by positivity
      calc (lo - r0 / (nn * d)) * nn ≤ lo * nn := by nlinarith
        _ ≤ (1 - 3 / (4 * 2 ^ ℓ)) * nn := mul_le_mul_of_nonneg_right hlo1 hnn0.le
        _ = (nn : ℝ) - 3 * (nn : ℝ) / (4 * 2 ^ ℓ) := by ring
    linarith
  have hi : i < nn := by exact_mod_cast hiR
  obtain ⟨t, ht, hgrid⟩ := grid_exp H hab P hP3 i hi
  obtain ⟨err, he0, he1, hsh⟩ := shadow H L t
  refine ⟨3 ^ H * L + sH H + 2 * nE H * t, by
    have : 2 * nE H * t ≤ 2 * nE H * nn := Nat.mul_le_mul_left _ ht.le
    omega, ?_⟩
  rw [occursAt_iff_orbit_mem 2 le_rfl _ w hw, orbit]
  push_cast
  rw [hsh]
  -- split off the integer part of `g^t P / F`
  set A := (4 ^ nE H) ^ t * P
  have hA : (A : ℝ) / F H = (A / F H : ℕ) + ((r0 + i * d : ℕ) : ℝ) / (nn * d) := by
    have hAF : A % F H = r0 + i * d := hgrid
    have hdm : A = F H * (A / F H) + (r0 + i * d) := by
      rw [← hAF]; exact (Nat.div_add_mod A (F H)).symm
    have hcast : (A : ℝ) = (F H : ℝ) * ((A / F H : ℕ) : ℝ) + ((r0 + i * d : ℕ) : ℝ) := by
      exact_mod_cast hdm
    have hFR' : ((F H : ℕ) : ℝ) ≠ 0 := by rw [hFR]; positivity
    rw [hcast, add_div, mul_div_cancel_left₀ _ hFR', hFR]
  -- the point and the error
  have hpt : ((r0 + i * d : ℕ) : ℝ) / (nn * d) = r0 / (nn * d) + i / nn := by
    push_cast; field_simp
  have herr : err ≤ 1 / 2 ^ (ℓ + 2) := by
    have hLb : sH H + 2 * nE H * t + ℓ + 3 ≤ L := by
      have : 2 * nE H * t ≤ 2 * nE H * nn := Nat.mul_le_mul_left _ ht.le
      omega
    have : (2 : ℝ) ^ (sH H + 2 * nE H * t) * 2 ^ (ℓ + 3) ≤ 2 ^ L := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc err ≤ 2 * 2 ^ (sH H + 2 * nE H * t) / 2 ^ L := he1
      _ ≤ 2 * 2 ^ (sH H + 2 * nE H * t) / (2 ^ (sH H + 2 * nE H * t) * 2 ^ (ℓ + 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) this
      _ = 1 / 2 ^ (ℓ + 2) := by rw [pow_succ]; field_simp
  have hval_lo : lo ≤ r0 / (nn * d) + i / nn := by
    have : lo - r0 / (nn * d) ≤ (i : ℝ) / nn := by rw [le_div_iff₀ hnn0]; exact hi1
    linarith
  have hval_hi : r0 / (nn * d) + i / nn < lo + 1 / 2 ^ (ℓ + 2) := by
    have : (i : ℝ) / nn < lo - r0 / (nn * d) + 1 / nn := by
      have := div_lt_div_of_pos_right hi2 hnn0
      rwa [add_div, mul_div_cancel_right₀ _ hnn0.ne'] at this
    linarith
  have hfr : Int.fract ((A : ℝ) / F H + err) = r0 / (nn * d) + i / nn + err := by
    rw [hA, hpt, add_assoc, Int.fract_eq_iff]
    refine ⟨by positivity, ?_, ⟨((A / F H : ℕ) : ℤ), by rw [Int.cast_natCast]; ring⟩⟩
    have : lo + 1 / 2 ^ (ℓ + 2) + 1 / 2 ^ (ℓ + 2) ≤ 1 := by
      simp only [lo]; rw [hpow]
      have : (c : ℝ) / 2 ^ ℓ ≤ 1 - 1 / 2 ^ ℓ := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one h2l]; linarith
      have e : 1 / (4 * (2 : ℝ) ^ ℓ) + 1 / (4 * 2 ^ ℓ) + 1 / (4 * 2 ^ ℓ) < 1 / 2 ^ ℓ := by
        field_simp; norm_num
      linarith
    linarith
  rw [show ((((4 ^ nE H) ^ t * PL H L : ℕ)) : ℝ) = (A : ℝ) by rfl, hfr]
  constructor
  · have : (c : ℝ) / 2 ^ ℓ ≤ lo := by
      have : (0 : ℝ) < 1 / 2 ^ (ℓ + 2) := by positivity
      simp only [lo]; linarith
    rw [show (blockNatVal 2 w : ℝ) = c from rfl, show (2 : ℝ) ^ w.length = 2 ^ ℓ from rfl]
    linarith
  · rw [show (blockNatVal 2 w : ℝ) + 1 = c + 1 from rfl, show (2 : ℝ) ^ w.length = 2 ^ ℓ from rfl,
      add_div]
    have : lo + 1 / 2 ^ (ℓ + 2) + 1 / 2 ^ (ℓ + 2) < c / 2 ^ ℓ + 1 / 2 ^ ℓ := by
      simp only [lo]; rw [hpow]
      have e : 1 / (4 * (2 : ℝ) ^ ℓ) + 1 / (4 * 2 ^ ℓ) + 1 / (4 * 2 ^ ℓ) < 1 / 2 ^ ℓ := by
        field_simp; norm_num
      linarith
    linarith

/-- **POSITIVE (dyadic roots of `e`).**  Every finite binary word `w` occurs in the binary
expansion of `exp (2^-L)` for **every** sufficiently large `L`. -/
theorem exp_dyadic_words (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    ∃ L₀, ∀ L, L₀ ≤ L → ∃ n, OccursAt 2 (Real.exp (1 / 2 ^ L)) w n := by
  set ℓ := w.length
  set H := ℓ + 4
  have ha : 3 ^ (ℓ + 3) ≤ aH H := aH_ge H (by omega)
  have h3 : 2 * ℓ + 9 ≤ 3 ^ (ℓ + 3) := by
    have h1 : ℓ < 3 ^ ℓ := Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ (ℓ + 3) = 27 * 3 ^ ℓ := by rw [pow_add]; ring
    omega
  have hab : H + 1 ≤ aH H := by omega
  have hnn : 2 ^ (ℓ + 2) ≤ 3 ^ (aH H - (H + 1)) := by
    calc 2 ^ (ℓ + 2) ≤ 3 ^ (ℓ + 2) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ (aH H - (H + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨sH H + 2 * nE H * 3 ^ (aH H - (H + 1)) + ℓ + 3, fun L hL => ?_⟩
  obtain ⟨n, -, hn⟩ := exp_words_at w hw H (by omega) hab hnn L hL
  exact ⟨n, hn⟩

end NormalNumbers.SqrtTwoRoutes.ExpDyadic
