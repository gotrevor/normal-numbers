/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpCutoff
import NormalNumbers.PadicValNatBridge

/-!
# Dyadic roots of `e`: the `q`-adic grid at cutoff `j`, for any odd prime `q`

Read `../../../MAZE.md` (row "Dyadic roots of e: prefix frequencies").

The all-`L` route needs grids for primes other than `3`, because for odd `L`
the numerator `numer (2^L) j` is divisible by `3` for `j ≡ 1 mod 3`.  For an odd prime `q`
and `j! = 2^s q^a m` with `m` prime to `2q`:

* `grid_hit_q`: the abstract orbit lemma of `ExpDyadic.grid_hit`, with `q` in place of `3`;
* `two_pow_order` (LTE, `padicValNat.pow_sub_pow`): if `q ∣ 2^n - 1` and `b = v_q (2^n - 1)` then
  `2^n ≡ 1 mod q^b` and no `0 < Δ < q^(a-b)` has `2^(nΔ) ≡ 1 mod q^a`;
* `mq_dvd`: `m ∣ 2^n - 1` for `n = nq j q h = Q_q · q^h` (`Q_q` the `q`-free part of `j!`) once
  `j ≤ q^h`;
* `padic_two_pow_nq`: `v_q (2^n - 1) = c₀ + h`, `c₀ = v_q (2^(q-1) - 1)`, once `q ≤ j + 1`;
* `grid_q`: the complete translated grid of mesh `1/G`, `G = q^(a - c₀ - h)`, for every
  numerator `P` prime to `q`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpPrime

open Finset

/-! ## The abstract orbit grid at a prime `q` -/

/-- **Orbit grid at `q`.**  The orbit `g^t P` modulo `q^a m` fills the residue class of `P`
modulo `q^b m`. -/
theorem grid_hit_q (q a b m g P : ℕ) (hm : 0 < m) (hq : 0 < q) (hba : b ≤ a)
    (hg : g ≡ 1 [MOD q ^ b * m]) (hord : ∀ Δ, 0 < Δ → Δ < q ^ (a - b) → ¬ g ^ Δ ≡ 1 [MOD q ^ a])
    (hgq : Nat.Coprime g q) (hPq : Nat.Coprime P q) (i : ℕ) (hi : i < q ^ (a - b)) :
    ∃ t, t < q ^ (a - b) ∧ g ^ t * P % (q ^ a * m) = P % (q ^ b * m) + i * (q ^ b * m) := by
  classical
  set n := q ^ (a - b) with hn
  set d := q ^ b * m with hd
  set F := q ^ a * m with hF
  have hFd : F = n * d := by
    rw [hF, hn, hd, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
  have hd0 : 0 < d := by positivity
  have hn0 : 0 < n := by positivity
  have hres : ∀ t, g ^ t * P % F % d = P % d := by
    intro t
    have h1 : g ^ t * P % F % d = g ^ t * P % d :=
      Nat.mod_mod_of_dvd _ (by rw [hFd]; exact Dvd.intro_left n rfl)
    rw [h1]
    have : g ^ t ≡ 1 [MOD d] := by simpa using hg.pow t
    have h2 : g ^ t * P ≡ 1 * P [MOD d] := this.mul_right P
    rw [one_mul] at h2; exact h2
  let f : Fin n → Fin n := fun t => ⟨g ^ (t : ℕ) * P % F / d, by
    rw [Nat.div_lt_iff_lt_mul hd0, ← hFd]; exact Nat.mod_lt _ (by rw [hFd]; positivity)⟩
  have hinj : Function.Injective f := by
    intro t t' htt
    simp only [f, Fin.mk.injEq] at htt
    have hr : g ^ (t : ℕ) * P % F = g ^ (t' : ℕ) * P % F := by
      rw [← Nat.mod_add_div (g ^ (t : ℕ) * P % F) d, ← Nat.mod_add_div (g ^ (t' : ℕ) * P % F) d,
        hres, hres, htt]
    have h3a : g ^ (t : ℕ) * P ≡ g ^ (t' : ℕ) * P [MOD q ^ a] :=
      (Nat.ModEq.of_mul_right m (show g ^ (t : ℕ) * P ≡ g ^ (t' : ℕ) * P [MOD F] from hr))
    have hcop : ∀ k, Nat.Coprime (g ^ k * P) (q ^ a) := fun k =>
      Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hgq) hPq)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · have e : g ^ (t' : ℕ) * P = g ^ (t : ℕ) * P * g ^ ((t' : ℕ) - t) := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e] at h3a
      have := Nat.ModEq.cancel_left_of_coprime (c := g ^ (t : ℕ) * P)
        (by rw [Nat.gcd_comm]; exact (hcop t)) (show g ^ (t : ℕ) * P * 1 ≡
          g ^ (t : ℕ) * P * g ^ ((t' : ℕ) - t) [MOD q ^ a] by simpa using h3a)
      exact hord _ (by omega) (by have := t'.isLt; omega) this.symm
    · have e : g ^ (t : ℕ) * P = g ^ (t' : ℕ) * P * g ^ ((t : ℕ) - t') := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e] at h3a
      have := Nat.ModEq.cancel_left_of_coprime (c := g ^ (t' : ℕ) * P)
        (by rw [Nat.gcd_comm]; exact (hcop t')) (show g ^ (t' : ℕ) * P * 1 ≡
          g ^ (t' : ℕ) * P * g ^ ((t : ℕ) - t') [MOD q ^ a] by simpa using h3a.symm)
      exact hord _ (by omega) (by have := t.isLt; omega) this.symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hinj
  obtain ⟨t, ht⟩ := hsurj ⟨i, hi⟩
  refine ⟨t, t.isLt, ?_⟩
  have hq' : g ^ (t : ℕ) * P % F / d = i := by
    have := congrArg Fin.val ht; simpa [f] using this
  rw [← Nat.mod_add_div (g ^ (t : ℕ) * P % F) d, hres, hq', mul_comm d i]

/-! ## LTE at an odd prime -/

/-- **Exact order of `2^n` at an odd prime `q`.** -/
theorem two_pow_order (q n a : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hn : n ≠ 0)
    (hqn : q ∣ 2 ^ n - 1) :
    2 ^ n ≡ 1 [MOD q ^ padicValNat q (2 ^ n - 1)] ∧
      ∀ Δ, 0 < Δ → Δ < q ^ (a - padicValNat q (2 ^ n - 1)) →
        ¬ (2 ^ n) ^ Δ ≡ 1 [MOD q ^ a] := by
  have : Fact q.Prime := ⟨hq⟩
  set b := padicValNat q (2 ^ n - 1)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow hn 2
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hq2n : ¬ q ∣ 2 ^ n := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h)
    exact hq2 this
  refine ⟨?_, fun Δ hΔ hΔn hmod => ?_⟩
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]
    exact pow_padicValNat_dvd
  · rw [← pow_mul, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))]
      at hmod
    have hlte := padicValNat.pow_sub_pow (x := 2 ^ n) (y := 1) (p := q) hodd (by omega)
      (by simpa using hqn) hq2n (n := Δ) (by omega)
    rw [one_pow, ← pow_mul] at hlte
    have hne : 2 ^ (n * Δ) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (n * Δ) := Nat.le_self_pow (by positivity) 2
      omega
    rw [padicValNat_dvd_iff_le hne, hlte, show 2 ^ n - 1 = 2 ^ n - 1 from rfl] at hmod
    have hdv : q ^ (a - b) ∣ Δ := by
      rw [padicValNat_dvd_iff_le (by omega)]; omega
    exact absurd (Nat.le_of_dvd hΔ hdv) (by omega)

/-! ## The arithmetic of the cutoff `j` at `q` -/

/-- `Q_q j`, the `q`-free part of `j!`. -/
def Qq (q j : ℕ) : ℕ := j.factorial / q ^ j.factorial.factorization q

/-- `m_q j`, the part of `j!` prime to `2q`. -/
def mq (q j : ℕ) : ℕ := Qq q j / 2 ^ (Qq q j).factorization 2

/-- `a_q j = v_q (j!)`. -/
def aq (q j : ℕ) : ℕ := j.factorial.factorization q

/-- The exponent `n = Q_q · q^h`. -/
def nq (q j h : ℕ) : ℕ := Qq q j * q ^ h

theorem Qq_ne (q j : ℕ) : Qq q j ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos q (Nat.factorial_ne_zero j))

theorem mq_ne (q j : ℕ) : mq q j ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 2 (Qq_ne q j))

theorem fact_eq_q (q j : ℕ) : j.factorial = q ^ aq q j * Qq q j :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem Qq_eq (q j : ℕ) : Qq q j = 2 ^ (Qq q j).factorization 2 * mq q j :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem coprime_Qq (q j : ℕ) (hq : q.Prime) : Nat.Coprime (Qq q j) q :=
  (Nat.coprime_ordCompl hq (Nat.factorial_ne_zero j)).symm

theorem mq_factorization (q j : ℕ) :
    (mq q j).factorization = ((j.factorial).factorization.erase q).erase 2 := by
  rw [mq, Nat.factorization_ordCompl, Qq, Nat.factorization_ordCompl]

theorem mq_coprime (q j : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime (mq q j) q := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.Coprime, Nat.Prime.coprime_iff_not_dvd hq,
    Nat.Prime.dvd_iff_one_le_factorization hq (mq_ne q j), mq_factorization,
    Finsupp.erase_ne hq2, Finsupp.erase_same]
  omega

theorem nq_ne (q j h : ℕ) (hq : 0 < q) : nq q j h ≠ 0 := mul_ne_zero (Qq_ne q j) (by positivity)

/-- Every prime-power divisor of `j!` prime to `2q` divides `2^n - 1`, once `j ≤ q^h`. -/
theorem prime_pow_dvd_q (q j h p e : ℕ) (hq : q.Prime) (hjq : j ≤ q ^ h) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (he : 1 ≤ e) (hpe : p ^ e ∣ j.factorial) :
    p ^ e ∣ 2 ^ nq q j h - 1 := by
  have hp1 : 2 ≤ p := hp.two_le
  have hq1 : 2 ≤ q := hq.two_le
  have hpj : p ≤ j := (hp.dvd_factorial).1 (dvd_trans (dvd_pow_self p (by omega)) hpe)
  have hcopq : ∀ k, Nat.Coprime k q → Nat.Coprime k (q ^ aq q j) := fun k hk => hk.pow_right _
  have hpqc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpeQ : p ^ e ∣ Qq q j := by
    have := hpe; rw [fact_eq_q q j] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcopq _ (hpqc.pow_left e)) this
  set v := (p - 1).factorization q
  set w := (p - 1) / q ^ v
  have hp1w : p - 1 = q ^ v * w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hwq : Nat.Coprime w q := (Nat.coprime_ordCompl hq (by omega)).symm
  have hpN : p - 1 ∣ j.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hwQ : w ∣ Qq q j := by
    have : w ∣ j.factorial := dvd_trans (Nat.ordCompl_dvd _ _) hpN
    rw [fact_eq_q q j] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (hcopq _ hwq) this
  have hcpp1 : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right (m := 1) (n := p) (by omega)).2 (Nat.coprime_one_right p)
  have hcpw : Nat.Coprime (p ^ (e - 1)) w :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd _ _) hcpp1)
  have hpwQ : p ^ (e - 1) * w ∣ Qq q j :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcpw
      (dvd_trans (pow_dvd_pow p (by omega)) hpeQ) hwQ
  have hvh : v ≤ h := by
    have h1 : q ^ v ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have h2 : q ^ v < q ^ (h + 1) := by
      calc q ^ v ≤ p - 1 := h1
        _ < q ^ h := by omega
        _ < q ^ (h + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).1 h2
    omega
  have htot : (p ^ e).totient ∣ nq q j h := by
    rw [Nat.totient_prime_pow hp (by omega), hp1w, nq,
      show p ^ (e - 1) * (q ^ v * w) = (p ^ (e - 1) * w) * q ^ v by ring]
    exact mul_dvd_mul hpwQ (pow_dvd_pow q hvh)
  have h2c : Nat.Coprime 2 (p ^ e) :=
    ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)).pow_right e
  have hmod := Nat.ModEq.pow_totient h2c
  obtain ⟨k, hk⟩ := htot
  have : 2 ^ nq q j h ≡ 1 [MOD p ^ e] := by
    rw [hk, pow_mul]; simpa using hmod.pow k
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 this.symm

/-- **The part of `j!` prime to `2q` divides `2^n - 1`** (`j ≤ q^h`). -/
theorem mq_dvd (q j h : ℕ) (hq : q.Prime) (hjq : j ≤ q ^ h) : mq q j ∣ 2 ^ nq q j h - 1 := by
  have hne : 2 ^ nq q j h - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ nq q j h := Nat.le_self_pow (nq_ne q j h hq.pos) 2
    omega
  rw [← Nat.factorization_le_iff_dvd (mq_ne q j) hne, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2; rw [mq_factorization, Finsupp.erase_same]; exact Nat.zero_le _
    by_cases h3 : p = q
    · subst h3; rw [mq_factorization, Finsupp.erase_ne h2, Finsupp.erase_same]
      exact Nat.zero_le _
    set e := (mq q j).factorization p
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    have hpe : p ^ e ∣ j.factorial := by
      have h1 : p ^ e ∣ mq q j := Nat.ordProj_dvd _ _
      have h2' : mq q j ∣ j.factorial := by
        rw [fact_eq_q q j, Qq_eq q j]
        exact ⟨q ^ aq q j * 2 ^ (Qq q j).factorization 2, by ring⟩
      exact dvd_trans h1 h2'
    exact (hp.pow_dvd_iff_le_factorization hne).1 (prime_pow_dvd_q q j h p e hq hjq hp h2 h3 h0 hpe)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `c₀ q = v_q (2^(q-1) - 1)` (`= 1` unless `q` is a Wieferich prime). -/
def c0 (q : ℕ) : ℕ := padicValNat q (2 ^ (q - 1) - 1)

theorem q_dvd_fermat (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : q ∣ 2 ^ (q - 1) - 1 := by
  have h2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  have := Nat.ModEq.pow_totient h2
  rw [Nat.totient_prime hq] at this
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 this.symm

/-- **The `q`-adic valuation of `2^n - 1`**: `c₀ + h`, once `q ≤ j + 1`. -/
theorem padic_two_pow_nq (q j h : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqj : q ≤ j + 1) :
    padicValNat q (2 ^ nq q j h - 1) = c0 q + h := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  -- `q - 1 ∣ Q_q`
  have hq1Q : q - 1 ∣ Qq q j := by
    have h1 : q - 1 ∣ j.factorial := Nat.dvd_factorial (by omega) (by omega)
    rw [fact_eq_q q j] at h1
    have hc : Nat.Coprime (q - 1) (q ^ aq q j) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left q))
    exact hc.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := hq1Q
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact Qq_ne q j hk
  have hn : nq q j h = (q - 1) * (k * q ^ h) := by rw [nq, hk]; ring
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hlt : 1 < 2 ^ (q - 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hq2n : ¬ q ∣ 2 ^ (q - 1) := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  have hlte := padicValNat.pow_sub_pow (x := 2 ^ (q - 1)) (y := 1) (p := q) hodd hlt
    (by simpa using q_dvd_fermat q hq hq2) hq2n (n := k * q ^ h) (by positivity)
  rw [one_pow, ← pow_mul, ← hn] at hlte
  rw [hlte, c0, padicValNat.mul hk0 (by positivity), padicValNat.prime_pow]
  have hkq : padicValNat q k = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have : q ∣ Qq q j := hk ▸ dvd_mul_of_dvd_right hd _
    have hc := coprime_Qq q j hq
    exact (Nat.Prime.coprime_iff_not_dvd hq).1 hc.symm this
  omega

/-- **The `q`-adic grid at cutoff `j`.** -/
theorem grid_q (q j h : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqj : q ≤ j + 1) (hjq : j ≤ q ^ h)
    (hb : c0 q + h ≤ aq q j) (P : ℕ) (hP : Nat.Coprime P q) (i : ℕ)
    (hi : i < q ^ (aq q j - (c0 q + h))) :
    ∃ t, t < q ^ (aq q j - (c0 q + h)) ∧ (2 ^ nq q j h) ^ t * P % (q ^ aq q j * mq q j)
      = P % (q ^ (c0 q + h) * mq q j) + i * (q ^ (c0 q + h) * mq q j) := by
  have hn := nq_ne q j h hq.pos
  have hqn : q ∣ 2 ^ nq q j h - 1 := by
    have hv := padic_two_pow_nq q j h hq hq2 hqj
    have : Fact q.Prime := ⟨hq⟩
    have hne : 2 ^ nq q j h - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ nq q j h := Nat.le_self_pow hn 2
      omega
    have h1 : 1 ≤ c0 q := by
      rw [c0]
      exact one_le_padicValNat_of_dvd (by
        have : 2 ≤ 2 ^ (q - 1) := Nat.le_self_pow (by have := hq.two_le; omega) 2
        omega) (q_dvd_fermat q hq hq2)
    have hd : q ^ padicValNat q (2 ^ nq q j h - 1) ∣ 2 ^ nq q j h - 1 := pow_padicValNat_dvd
    rw [hv] at hd
    exact dvd_trans (dvd_pow_self q (by omega)) hd
  obtain ⟨h1, h2⟩ := two_pow_order q (nq q j h) (aq q j) hq hq2 hn hqn
  rw [padic_two_pow_nq q j h hq hq2 hqj] at h1 h2
  have hm1 : 2 ^ nq q j h ≡ 1 [MOD mq q j] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).2 (mq_dvd q j h hq hjq)).symm
  have hcop : Nat.Coprime (q ^ (c0 q + h)) (mq q j) :=
    ((mq_coprime q j hq hq2).symm.pow_left _)
  exact grid_hit_q q (aq q j) (c0 q + h) (mq q j) (2 ^ nq q j h) P
    (Nat.pos_of_ne_zero (mq_ne q j)) hq.pos hb
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, hm1⟩) h2
    (Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))) hP i hi

end NormalNumbers.SqrtTwoRoutes.ExpPrime
