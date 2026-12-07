/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolMiddleInputs

/-!
# Ridout's theorem gives the Corvaja–Zannier input (word decay, faithfulness of cited inputs)

`ConjecturePoolMiddleInputs` cites `Literature.CorvajaZannierTwoThree` (`‖2^m/3^j‖ ≥ 2^(-m/k)`
for large `m`, all `j` with `3^j < 2^m`) as a specialization of the Main Theorem of
Corvaja–Zannier (arXiv:math/0403522).  Its docstring flags the pseudo-Pisot exclusion as the step
that most needs an expert check.  This file removes that step: the same statement follows from a
1957 theorem of classical type, Ridout's `p`-adic Thue–Siegel–Roth theorem, in the one instance
`ξ = 1`, numerators powers of `2`, denominators `Q·3^j`.

* `Literature.RidoutTwoThree`: the cited instance (docstring: the general statement and the
  parameters).
* `ridout_nat`: the instance for all `μ` at once, in integer form, by a grid `μ = i/n`,
  `κ = (i+1)/n`, `i ≤ n`, and the least admissible `i`.
* `exists_window_bound`: `3^(4kj) ≤ |Q0·3^j - 2^m|^(4k) · 2^(2m+2)` for large `m` (reduce
  `Q0 = 2^e Q'`, `Q'` odd, to a coprime pair; the finitely many exceptions have bounded
  `j`).
* **`corvajaZannierTwoThree_of_ridout`** and `eventually_twistRunSites_linear_eq_empty_of_ridout`:
  no runs of length `≥ N/k` in the triangle of `2^n`, from Ridout.

This is Mahler's 1957 argument for `‖(p/q)^n‖ > e^(-εn)` (which applies Ridout with `ξ = 1`)
with the exponents of `2` and `3` decoupled.  It is a faithfulness improvement, not new
mathematics on the crux: the input is still ineffective and still only sees runs of linear length.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- **Ridout's theorem, instance `ξ = 1`, `P = {2}`, `λ = 0`, `Q = {3}` (literature hypothesis).**
D. Ridout, "Rational approximations to algebraic numbers", Mathematika 4 (1957), 125–131.
General statement (as transcribed, e.g. in Mahler's 1957 application to `‖(p/q)^n‖`): let `ξ` be
a nonzero real algebraic number, `P`, `Q` finite sets of primes, `0 ≤ λ, μ ≤ 1`, `c > 0`.  Write
`p = p*·p'`, `q = q*·q'` with `p'` a `P`-unit, `q'` a `Q`-unit, `|p*| ≤ c|p|^λ`, `q* ≤ c q^μ`,
`q > 0`.  Then for every `κ > λ + μ` the inequality `|ξ - p/q| < q^(-κ)` has only finitely many
solutions in coprime `p, q`.
Instance: `ξ = 1`, `p = 2^a` (`p* = 1`, `λ = 0`, `c = 1`), `q = Q·3^j` with `Q` odd and
`Q ≤ q^μ` (so `gcd(p, q) = 1` and `q* ≤ Q`).  The set below is the image of the solution set
under `(p, q) ↦ (log₂ p, q)`, so it is finite.  Faithful-or-weaker if the general statement
is as above.  The steps an expert should check: that rational `ξ` is admitted (Mahler uses
`ξ = 1`; the statement then is a `p`-adic / `S`-unit statement, not Roth's irrational case),
and the convention `q* ≤ c q^μ` (here `q*` may be taken to be `Q`, or its prime-to-3 part, which
is smaller).  Ineffective.  Also a special case of Schlickewei's `p`-adic Subspace theorem. -/
def Literature.RidoutTwoThree : Prop :=
  ∀ μ κ : ℝ, 0 ≤ μ → μ ≤ 1 → μ < κ →
    {x : ℕ × ℕ | ∃ Q j : ℕ, x.2 = Q * 3^j ∧ Odd Q ∧ (Q : ℝ) ≤ (x.2 : ℝ)^μ ∧
      |1 - (2:ℝ)^x.1 / x.2| < (x.2 : ℝ)^(-κ)}.Finite

theorem ridout_le_rpow_div_iff {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) {i n : ℕ} (hn : 0 < n) :
    y ≤ x ^ ((i:ℝ)/n) ↔ y^n ≤ x^i := by
  have h : (x ^ ((i:ℝ)/n))^n = x^i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  rw [← h]
  exact (pow_le_pow_iff_left₀ hy (by positivity) hn.ne').symm

theorem ridout_lt_rpow_neg_div_iff {D x : ℝ} (hD : 0 ≤ D) (hx : 0 < x) {i n : ℕ} (hn : 0 < n) :
    D < x ^ (-((i:ℝ)/n)) ↔ D^n * x^i < 1 := by
  have hz : 0 < x ^ ((i:ℝ)/n) := Real.rpow_pos_of_pos hx _
  have h : (x ^ ((i:ℝ)/n))^n = x^i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  rw [Real.rpow_neg hx.le]
  have step : D < (x ^ ((i:ℝ)/n))⁻¹ ↔ D * x ^ ((i:ℝ)/n) < 1 := by
    constructor
    · intro h1
      have := mul_lt_mul_of_pos_right h1 hz
      rwa [inv_mul_cancel₀ hz.ne'] at this
    · intro h1
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hz.le
      rw [inv_mul_cancel₀ hz.ne'] at this
      linarith
  rw [step, ← pow_lt_one_iff_of_nonneg (mul_nonneg hD hz.le) hn.ne', mul_pow, h]

/-- **Ridout, integer form.**  For every `n ≥ 1` only finitely many pairs `(a, q)`,
`q = Q·3^j` with `Q` odd, have `|q - 2^a|^n · Q^n · q^2 < q^n`. -/
theorem ridout_nat (hR : Literature.RidoutTwoThree) {n : ℕ} (hn : 0 < n) :
    {x : ℕ × ℕ | ∃ Q j : ℕ, x.2 = Q * 3^j ∧ Odd Q ∧
      ((x.2 : ℤ) - 2^x.1).natAbs ^ n * Q^n * x.2^2 < x.2^n}.Finite := by
  have hfin : (⋃ i ∈ Finset.range (n+1),
      {x : ℕ × ℕ | ∃ Q j : ℕ, x.2 = Q * 3^j ∧ Odd Q ∧ (Q : ℝ) ≤ (x.2 : ℝ)^((i:ℝ)/n) ∧
        |1 - (2:ℝ)^x.1 / x.2| < (x.2 : ℝ)^(-(((i+1 : ℕ) : ℝ)/n))}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    refine hR _ _ (by positivity) ?_ ?_
    · rw [div_le_one hnr]; exact_mod_cast hi'
    · apply div_lt_div_of_pos_right _ hnr; push_cast; linarith
  refine hfin.subset ?_
  rintro ⟨a, q⟩ ⟨Q, j, hq, hQ, hlt⟩
  simp only at hq hlt
  have hQ1 : 1 ≤ Q := hQ.pos
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQq : Q ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hex : ∃ i, Q^n ≤ q^i := ⟨n, Nat.pow_le_pow_left hQq n⟩
  classical
  set i := Nat.find hex with hidef
  have hspec : Q^n ≤ q^i := Nat.find_spec hex
  have hin : i ≤ n := Nat.find_min' hex (Nat.pow_le_pow_left hQq n)
  set D := ((q : ℤ) - 2^a).natAbs with hD
  -- `D^n q^(i+1) < q^n`
  have hkey : D^n * q^(i+1) < q^n := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · have hQ' : Q^n ≤ 1 := by rw [h0, pow_zero] at hspec; exact hspec
      have hQe : Q = 1 := by
        have := Nat.pow_le_one_iff hn.ne' |>.1 hQ'
        omega
      rw [h0]
      rw [hQe, one_pow, mul_one] at hlt
      calc D^n * q^(0+1) = D^n * q := by ring
        _ ≤ D^n * q^2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ < q^n := hlt
    · have hnot : ¬ Q^n ≤ q^(i-1) := Nat.find_min hex (by omega)
      push Not at hnot
      calc D^n * q^(i+1) = D^n * q^(i-1) * q^2 := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ D^n * Q^n * q^2 := by gcongr
        _ < q^n := hlt
  refine Set.mem_biUnion (x := i) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ⟨Q, j, hq, hQ, ?_, ?_⟩
  · exact (ridout_le_rpow_div_iff (by positivity) (by positivity) hn).2 (by exact_mod_cast hspec)
  · have hqpos : (0:ℝ) < q := by exact_mod_cast hq1
    have habs : |1 - (2:ℝ)^a / q| = (D : ℝ) / q := by
      have e : (1:ℝ) - 2^a / q = ((q:ℝ) - 2^a) / q := by field_simp
      rw [e, abs_div, abs_of_pos hqpos]
      congr 1
      rw [hD, Nat.cast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [habs, ridout_lt_rpow_neg_div_iff (by positivity) hqpos hn, div_pow]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact_mod_cast hkey

/-- Ridout, read at a window: a two-sided bound for `|Q0·3^j - 2^m|`. -/
theorem exists_window_bound (hR : Literature.RidoutTwoThree) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m₀ : ℕ, ∀ m j Q0 D0 : ℕ, m₀ ≤ m → 1 ≤ j → 1 ≤ Q0 → Q0 * 3^j ≤ 2^(m+1) →
      (((Q0 * 3^j : ℕ) : ℤ) - 2^m).natAbs = D0 → 1 ≤ D0 →
      3^(4*k*j) ≤ D0^(4*k) * 2^(2*m+2) := by
  have hF := ridout_nat hR (n := 4*k) (by omega)
  obtain ⟨A, hA⟩ := (hF.image Prod.fst).bddAbove
  refine ⟨4*k*(A+1), fun m j Q0 D0 hm hj hQ0 hle hD0 hD1 => ?_⟩
  obtain ⟨e, Q', hQ', rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := Q0) (by omega)
  have h3 : 3 ≤ 3^j := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^j := Nat.pow_le_pow_right (by norm_num) hj
  have hQ'1 : 1 ≤ Q' := hQ'.pos
  have he : e < m := by
    have h1 : 2^(e+1) < 2^(m+1) := by
      calc 2^(e+1) = 2 * 2^e := by ring
        _ < 3 * 2^e := by have := Nat.one_le_two_pow (n := e); omega
        _ ≤ 2^e * Q' * 3^j := by
          calc 3 * 2^e ≤ 3^j * (2^e * Q') := Nat.mul_le_mul h3 (Nat.le_mul_of_pos_right _ hQ'1)
            _ = _ := by ring
        _ ≤ 2^(m+1) := hle
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  obtain ⟨a, rfl⟩ : ∃ a, m = e + a := ⟨m - e, by omega⟩
  set q := Q' * 3^j with hqdef
  have hqle : q ≤ 2^(a+1) := by
    have h1 : 2^e * q ≤ 2^e * 2^(a+1) := by
      calc 2^e * q = 2^e * Q' * 3^j := by rw [hqdef]; ring
        _ ≤ 2^(e+a+1) := hle
        _ = 2^e * 2^(a+1) := by rw [← pow_add, add_assoc]
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  set D' := ((q : ℤ) - 2^a).natAbs with hD'
  have hDD : D0 = 2^e * D' := by
    rw [← hD0, hD']
    have : ((2^e * Q' * 3^j : ℕ) : ℤ) - 2^(e+a) = 2^e * ((q:ℤ) - 2^a) := by
      rw [hqdef]; push_cast; ring
    rw [this, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hD'le : D' ≤ D0 := by rw [hDD]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h22 : 2^(2*a+2) ≤ 2^(2*(e+a)+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hmem : (a, q) ∈ {x : ℕ × ℕ | ∃ Q j : ℕ, x.2 = Q * 3^j ∧ Odd Q ∧
      ((x.2 : ℤ) - 2^x.1).natAbs ^ (4*k) * Q^(4*k) * x.2^2 < x.2^(4*k)}
  · have haA : a ≤ A := hA ⟨(a, q), hmem, rfl⟩
    have h3q : 3^j ≤ q := by rw [hqdef]; exact Nat.le_mul_of_pos_left _ hQ'1
    calc 3^(4*k*j) = (3^j)^(4*k) := by rw [← pow_mul]; ring_nf
      _ ≤ (2^(A+1))^(4*k) := by
          apply Nat.pow_le_pow_left
          exact h3q.trans (hqle.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ = 2^(4*k*(A+1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2^(2*(e+a)+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ D0^(4*k) * 2^(2*(e+a)+2) :=
          Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  · have hnot : q^(4*k) ≤ D'^(4*k) * Q'^(4*k) * q^2 := by
      by_contra hc
      push Not at hc
      exact hmem ⟨Q', j, rfl, hQ', hc⟩
    have hcancel : 3^(4*k*j) ≤ D'^(4*k) * q^2 := by
      have e1 : q^(4*k) = Q'^(4*k) * 3^(4*k*j) := by
        rw [hqdef, mul_pow, ← pow_mul]; ring_nf
      rw [e1] at hnot
      have hpos : 0 < Q'^(4*k) := Nat.pow_pos hQ'1
      have : Q'^(4*k) * 3^(4*k*j) ≤ Q'^(4*k) * (D'^(4*k) * q^2) := by
        calc _ ≤ D'^(4*k) * Q'^(4*k) * q^2 := hnot
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this hpos
    calc 3^(4*k*j) ≤ D'^(4*k) * q^2 := hcancel
      _ ≤ D0^(4*k) * (2^(a+1))^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD'le _)
          (Nat.pow_le_pow_left hqle _)
      _ = D0^(4*k) * 2^(2*a+2) := by rw [← pow_mul]; ring_nf
      _ ≤ D0^(4*k) * 2^(2*(e+a)+2) := Nat.mul_le_mul_left _ h22

/-- **The Corvaja–Zannier input follows from Ridout's theorem.**  For every `k ≥ 1`, eventually
`‖2^m/3^j‖ ≥ 2^(-m/k)` for all `1 ≤ j` with `3^j < 2^m`, in the integer form of
`Literature.CorvajaZannierTwoThree`.  Proof: `exists_window_bound` with `Q0 = ⌊2^m/3^j⌋`
(distance `R = 2^m mod 3^j`) and with `Q0 + 1` (distance `3^j - R`), then a fourth root. -/
@[blueprint (title := "Ridout's theorem implies the Corvaja-Zannier bound used for runs of linear length in the powers of 2")]
theorem corvajaZannierTwoThree_of_ridout (hR : Literature.RidoutTwoThree) :
    Literature.CorvajaZannierTwoThree := by
  intro k hk
  obtain ⟨m₀, h⟩ := exists_window_bound hR hk
  refine ⟨m₀ + 1, fun m j hm hj hlt => ?_⟩
  have hdiv := Nat.div_add_mod (2^m) (3^j)
  set R := 2^m % 3^j with hRdef
  set Q0 := 2^m / 3^j with hQ0def
  have h3pos : 0 < 3^j := by positivity
  have hRlt : R < 3^j := Nat.mod_lt _ h3pos
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · exfalso
      have hd : 3^j ∣ 2^m := Nat.dvd_of_mod_eq_zero h0
      have h3 : 3 ∣ 2^m := (dvd_pow_self 3 (by omega)).trans hd
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega
    · exact h0
  have hQ0 : 1 ≤ Q0 := Nat.div_pos hlt.le h3pos
  have fin : ∀ D0, 3^(4*k*j) ≤ D0^(4*k) * 2^(2*m+2) → 3^(j*k) ≤ 2^m * D0^k := by
    intro D0 hD
    have h4 : (3^(j*k))^4 ≤ (2^m * D0^k)^4 := by
      calc (3^(j*k))^4 = 3^(4*k*j) := by rw [← pow_mul]; ring_nf
        _ ≤ D0^(4*k) * 2^(2*m+2) := hD
        _ ≤ D0^(4*k) * 2^(4*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (by omega))
        _ = (2^m * D0^k)^4 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h4
  have hcast : ((3^j * Q0 : ℕ) : ℤ) + R = 2^m := by exact_mod_cast hdiv
  constructor
  · refine fin R (h m j Q0 R (by omega) hj hQ0 ?_ ?_ hR1)
    · calc Q0 * 3^j ≤ 2^m := by rw [mul_comm]; omega
        _ ≤ 2^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have : ((Q0 * 3^j : ℕ) : ℤ) - 2^m = -(R : ℤ) := by
        push_cast at hcast ⊢; linarith
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  · refine fin (3^j - R) (h m j (Q0+1) (3^j - R) (by omega) hj (by omega) ?_ ?_ (by omega))
    · have e2 : 2^(m+1) = 2^m + 2^m := by ring
      have : (Q0 + 1) * 3^j = 3^j * Q0 + 3^j := by ring
      omega
    · have : (((Q0 + 1) * 3^j : ℕ) : ℤ) - 2^m = ((3^j - R : ℕ) : ℤ) := by
        rw [Nat.cast_sub hRlt.le]
        push_cast at hcast ⊢; linarith
      rw [this, Int.natAbs_natCast]

/-- **No runs of linear length, from Ridout.**  For every `k ≥ 1`, eventually the triangle of
`2^n`, `n ≤ N`, has no run of `≥ N/k` equal ternary digits `0` or `2`
(`eventually_twistRunSites_linear_eq_empty` with its Corvaja–Zannier input discharged). -/
theorem eventually_twistRunSites_linear_eq_empty_of_ridout (hR : Literature.RidoutTwoThree)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, N ≤ r * k → twistRunSites 1 N r = ∅ :=
  eventually_twistRunSites_linear_eq_empty (corvajaZannierTwoThree_of_ridout hR) k hk

end NormalNumbers.ConjecturePoolDigits
