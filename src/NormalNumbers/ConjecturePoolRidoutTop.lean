/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolRidout

/-!
# The top cut from Ridout instead of Matveev (word decay, faithfulness of cited inputs)

The lane's headline `siteWordDecay_iff_middleZeroRuns` (`ConjecturePoolMiddleRuns.lean`) rests on
two cited inputs: A2 (`FurstenbergAtomlessRigidity`) and Matveev (`MatveevThreeLogs`, transcribed
from memory; primary source unread).  Matveev is used once: runs that reach the top `τ₀` digits of
the row are short, so they sit in a thin top strip (`exists_topAnchoredD_strip`).

A share statement does not need Matveev's logarithmic run bound.  Ridout's theorem gives runs of
length at most `n/k` for every fixed `k` (no linear runs), which puts the top-anchored runs in a
top strip of height `τ₀ + N/k + C`, a share `O(τ₀/N + 1/k)`, and `k` is free.  This file proves:

* `Literature.RidoutTwoThreeC`: Ridout's theorem, instance `ξ = 1`, numerators `b·2^a` with
  `b ≤ c` (`λ = 0`), denominators `Q·3^j` (`Q ≤ q^μ`), coprime pairs.
* `exists_window_boundD`, `exists_run_le_of_ridout`: runs of `d·2^n` have length `≤ (n+1+d)/(2k)`
  for large `n`.
* `exists_topAnchoredD_strip_of_ridout`, `highOffsetD_iff_middleD_of_strip`.
* **`siteWordDecay_iff_middleZeroRuns_of_ridout`**: the headline with Ridout in place of Matveev,
  same conclusion, same cuts.

So the headline holds under A2 together with either cited input, and the Matveev transcription is
no longer load-bearing.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-- **Ridout's theorem, instance `ξ = 1`, `P = {2}`, `λ = 0`, `Q = {3}` (literature hypothesis).**
D. Ridout, "Rational approximations to algebraic numbers", Mathematika 4 (1957), 125–131; the
general statement is transcribed in the docstring of `Literature.RidoutTwoThree`.  Instance:
`p = b·2^a` with `1 ≤ b ≤ c` (`p* = b`, `λ = 0`, constant `c`), `q = Q·3^j` with `Q ≤ q^μ`
(`q* ≤ Q`), `gcd(p, q) = 1`, `κ > μ`.  The set below is the image of the solution set under
`(p, q) ↦ (b, a, q)` (`b` the odd part of `p` up to the factor `2^a`, finitely many choices
per `p`), so it is finite.  Faithful-or-weaker if the general statement is as transcribed.
Steps to check: rational `ξ` admitted (Mahler 1957 uses `ξ = 1`), the convention `|p*| ≤ c|p|^λ`
at `λ = 0` (a bounded non-`S` part), the convention for `q*`.  Ineffective. -/
def Literature.RidoutTwoThreeC : Prop :=
  ∀ c : ℕ, ∀ μ κ : ℝ, 0 ≤ μ → μ ≤ 1 → μ < κ →
    {x : ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ c ∧ ∃ Q j : ℕ, x.2.2 = Q * 3^j ∧
      Nat.Coprime (x.1 * 2^x.2.1) x.2.2 ∧ (Q : ℝ) ≤ (x.2.2 : ℝ)^μ ∧
      |1 - ((x.1 * 2^x.2.1 : ℕ) : ℝ) / x.2.2| < (x.2.2 : ℝ)^(-κ)}.Finite

/-- **Ridout with bounded numerator cofactor, integer form.** -/
theorem ridout_natC (hR : Literature.RidoutTwoThreeC) (c : ℕ) {n : ℕ} (hn : 0 < n) :
    {x : ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ c ∧ ∃ Q j : ℕ, x.2.2 = Q * 3^j ∧
      Nat.Coprime (x.1 * 2^x.2.1) x.2.2 ∧
      ((x.2.2 : ℤ) - (x.1 * 2^x.2.1 : ℕ)).natAbs ^ n * Q^n * x.2.2^2 < x.2.2^n}.Finite := by
  have hfin : (⋃ i ∈ Finset.range (n+1),
      {x : ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ c ∧ ∃ Q j : ℕ, x.2.2 = Q * 3^j ∧
        Nat.Coprime (x.1 * 2^x.2.1) x.2.2 ∧ (Q : ℝ) ≤ (x.2.2 : ℝ)^((i:ℝ)/n) ∧
        |1 - ((x.1 * 2^x.2.1 : ℕ) : ℝ) / x.2.2| < (x.2.2 : ℝ)^(-(((i+1 : ℕ) : ℝ)/n))}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    refine hR c _ _ (by positivity) ?_ ?_
    · rw [div_le_one hnr]; exact_mod_cast hi'
    · apply div_lt_div_of_pos_right _ hnr; push_cast; linarith
  refine hfin.subset ?_
  rintro ⟨b, a, q⟩ ⟨hb1, hbc, Q, j, hq, hcop, hlt⟩
  simp only at hq hlt hcop hb1 hbc
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hlt
    have : 0 < n := hn
    simp [Nat.zero_pow this] at hlt
  have hQ1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · exact absurd (by rw [hq, h, zero_mul]) hq0
    · exact h
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
  have hQq : Q ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hex : ∃ i, Q^n ≤ q^i := ⟨n, Nat.pow_le_pow_left hQq n⟩
  classical
  set i := Nat.find hex with hidef
  have hspec : Q^n ≤ q^i := Nat.find_spec hex
  have hin : i ≤ n := Nat.find_min' hex (Nat.pow_le_pow_left hQq n)
  set D := ((q : ℤ) - (b * 2^a : ℕ)).natAbs with hD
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
  refine Set.mem_biUnion (x := i) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
    ⟨hb1, hbc, Q, j, hq, hcop, ?_, ?_⟩
  · exact (ridout_le_rpow_div_iff (by positivity) (by positivity) hn).2 (by exact_mod_cast hspec)
  · have hqpos : (0:ℝ) < q := by exact_mod_cast hq1
    have habs : |1 - ((b * 2^a : ℕ) : ℝ) / q| = (D : ℝ) / q := by
      have e : (1:ℝ) - ((b * 2^a : ℕ) : ℝ) / q = ((q:ℝ) - ((b * 2^a : ℕ) : ℝ)) / q := by
        field_simp
      rw [e, abs_div, abs_of_pos hqpos]
      congr 1
      rw [hD, Nat.cast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [habs, ridout_lt_rpow_neg_div_iff (by positivity) hqpos hn, div_pow]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact_mod_cast hkey

/-- **Ridout at a window of `d·2^m`.**  For `d ≥ 1` prime to 3 and `k ≥ 1`, for large `m`:
if `1 ≤ Q0`, `Q0·3^j ≤ 2·d·2^m` and `D0 = |Q0·3^j − d·2^m| ≥ 1`, then
`3^(4kj) ≤ D0^(4k)·(2·d·2^m)^2`. -/
theorem exists_window_boundD (hR : Literature.RidoutTwoThreeC) {d : ℕ} (hd1 : 1 ≤ d)
    (hd3 : ¬ 3 ∣ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m₀ : ℕ, ∀ m j Q0 D0 : ℕ, m₀ ≤ m → 1 ≤ j → 1 ≤ Q0 → Q0 * 3^j ≤ 2 * (d * 2^m) →
      (((Q0 * 3^j : ℕ) : ℤ) - (d * 2^m : ℕ)).natAbs = D0 → 1 ≤ D0 →
      3^(4*k*j) ≤ D0^(4*k) * (2 * (d * 2^m))^2 := by
  classical
  have hF := ridout_natC hR d (n := 4*k) (by omega)
  obtain ⟨A, hA⟩ := (hF.image fun x => x.2.1).bddAbove
  refine ⟨4*k*(d+A+1), fun m j Q0 D0 hm hj hQ0 hle hD0 hD1 => ?_⟩
  have hX0 : d * 2^m ≠ 0 := by positivity
  set X := d * 2^m with hX
  set g := Nat.gcd X Q0 with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hQ0
  obtain ⟨p, hp⟩ : g ∣ X := Nat.gcd_dvd_left X Q0
  obtain ⟨Q', hQ'⟩ : g ∣ Q0 := Nat.gcd_dvd_right X Q0
  have hcopQ : Nat.Coprime p Q' := by
    have := Nat.coprime_div_gcd_div_gcd (m := X) (n := Q0) hg0
    rw [← hg] at this
    have e1 : X / g = p := by rw [hp, Nat.mul_div_cancel_left _ hg0]
    have e2 : Q0 / g = Q' := by rw [hQ', Nat.mul_div_cancel_left _ hg0]
    rwa [e1, e2] at this
  have h3X : ¬ 3 ∣ X := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h' | h'
    · exact hd3 h'
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h'; omega
  have hp3 : Nat.Coprime p 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h; exact h3X (by rw [hp]; exact Dvd.dvd.mul_left h g)
  have hp0 : p ≠ 0 := by intro h; rw [h, mul_zero] at hp; exact hX0 hp
  obtain ⟨a, b, hbodd, hpab⟩ := Nat.exists_eq_two_pow_mul_odd hp0
  have hbd : b ∣ d := by
    have hbX : b ∣ d * 2^m := by
      rw [← hX, hp, hpab]; exact Dvd.intro_left (g * 2^a) (by ring)
    have hcop2 : Nat.Coprime b (2^m) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hbodd)
    exact hcop2.dvd_of_dvd_mul_right hbX
  have hb1 : 1 ≤ b := hbodd.pos
  have hbled : b ≤ d := Nat.le_of_dvd (by omega) hbd
  have hQ'1 : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with h | h
    · rw [h, mul_zero] at hQ'; omega
    · exact h
  set q := Q' * 3^j with hqdef
  have hcop : Nat.Coprime (b * 2^a) q := by
    rw [hqdef, mul_comm b, ← hpab]
    exact Nat.Coprime.mul_right hcopQ (Nat.Coprime.pow_right _ hp3)
  set D' := ((q : ℤ) - (b * 2^a : ℕ)).natAbs with hD'
  have hDD : D0 = g * D' := by
    rw [← hD0, hD']
    have : ((Q0 * 3^j : ℕ) : ℤ) - (X : ℕ) = (g : ℤ) * ((q : ℤ) - (b * 2^a : ℕ)) := by
      rw [hQ', hp, hpab, hqdef]; push_cast; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hD'le : D' ≤ D0 := by rw [hDD]; exact Nat.le_mul_of_pos_left _ hg0
  have hgq : g * q = Q0 * 3^j := by rw [hQ', hqdef]; ring
  have hqle2 : q ≤ 2 * p := by
    have h1 : g * q ≤ g * (2 * p) := by
      calc g * q = Q0 * 3^j := hgq
        _ ≤ 2 * X := hle
        _ = g * (2 * p) := by rw [hp]; ring
    exact Nat.le_of_mul_le_mul_left h1 hg0
  have hqX : q ≤ 2 * X := by
    calc q ≤ g * q := Nat.le_mul_of_pos_left _ hg0
      _ = Q0 * 3^j := hgq
      _ ≤ 2 * X := hle
  have h2m : 2^m ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hD0pow : 1 ≤ D0^(4*k) := Nat.one_le_pow _ _ (by omega)
  by_cases hmem : (b, a, q) ∈ {x : ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ d ∧ ∃ Q j : ℕ, x.2.2 = Q * 3^j ∧
      Nat.Coprime (x.1 * 2^x.2.1) x.2.2 ∧
      ((x.2.2 : ℤ) - (x.1 * 2^x.2.1 : ℕ)).natAbs ^ (4*k) * Q^(4*k) * x.2.2^2 < x.2.2^(4*k)}
  · have haA : a ≤ A := hA ⟨(b, a, q), hmem, rfl⟩
    have hdlt : d < 2^d := Nat.lt_two_pow_self
    have h3q : 3^j ≤ 2^(A+1+d) := by
      calc 3^j ≤ q := by rw [hqdef]; exact Nat.le_mul_of_pos_left _ hQ'1
        _ ≤ 2 * p := hqle2
        _ = 2 * (2^a * b) := by rw [hpab]
        _ ≤ 2 * (2^A * 2^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) haA) (by omega))
        _ = 2^(A+1+d) := by ring
    calc 3^(4*k*j) = (3^j)^(4*k) := by rw [← pow_mul]; ring_nf
      _ ≤ (2^(A+1+d))^(4*k) := Nat.pow_le_pow_left h3q _
      _ = 2^(4*k*(d+A+1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
      _ ≤ X := h2m
      _ ≤ (2 * X)^2 := by nlinarith
      _ ≤ D0^(4*k) * (2 * X)^2 := Nat.le_mul_of_pos_left _ hD0pow
  · have hnot : q^(4*k) ≤ D'^(4*k) * Q'^(4*k) * q^2 := by
      by_contra hc
      push Not at hc
      exact hmem ⟨hb1, hbled, Q', j, rfl, hcop, hc⟩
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
      _ ≤ D0^(4*k) * (2 * X)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD'le _)
          (Nat.pow_le_pow_left hqX _)


/-- **Runs of `d·2^n` are shorter than `(n+1+d)/(2k)`** (Ridout).  For large `n`, a run of
equal digits `0` or `2` on positions `σ … j-1` of `d·2^n` (`3^j ≤ d·2^n`) has
`2k(j − σ) ≤ n + 1 + d`. -/
theorem exists_run_le_of_ridout (hR : Literature.RidoutTwoThreeC) {d : ℕ} (hd1 : 1 ≤ d)
    (hd3 : ¬ 3 ∣ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m₀ : ℕ, ∀ n j σ : ℕ, m₀ ≤ n → 1 ≤ j → σ ≤ j → 3^j ≤ d * 2^n →
      ((d * 2^n) % 3^j < 3^σ ∨ 3^j - (d * 2^n) % 3^j ≤ 3^σ) → 2 * k * (j - σ) ≤ n + 1 + d := by
  obtain ⟨m₀, hw⟩ := exists_window_boundD hR hd1 hd3 hk
  refine ⟨m₀, fun n j σ hn hj hσj hsite hrun => ?_⟩
  set X := d * 2^n with hX
  have hdiv := Nat.div_add_mod X (3^j)
  set R := X % 3^j with hRdef
  set Q0 := X / 3^j with hQ0def
  have h3pos : 0 < 3^j := by positivity
  have hRlt : R < 3^j := Nat.mod_lt _ h3pos
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · exfalso
      have hd : 3^j ∣ X := Nat.dvd_of_mod_eq_zero h0
      have h3 : 3 ∣ X := (dvd_pow_self 3 (by omega)).trans hd
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h' | h'
      · exact hd3 h'
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h'; omega
    · exact h0
  have hQ0 : 1 ≤ Q0 := Nat.div_pos hsite h3pos
  have hcast : ((3^j * Q0 : ℕ) : ℤ) + R = (X : ℕ) := by exact_mod_cast hdiv
  -- the common finish
  have fin : ∀ D0, D0 ≤ 3^σ → 3^(4*k*j) ≤ D0^(4*k) * (2 * X)^2 →
      2 * k * (j - σ) ≤ n + 1 + d := by
    intro D0 hD0 h
    have h1 : 3^(4*k*σ) * 3^(4*k*(j-σ)) ≤ 3^(4*k*σ) * (2 * X)^2 := by
      calc 3^(4*k*σ) * 3^(4*k*(j-σ)) = 3^(4*k*j) := by
              rw [← pow_add]; congr 1
              have : σ + (j - σ) = j := by omega
              calc 4*k*σ + 4*k*(j-σ) = 4*k*(σ + (j-σ)) := by ring
                _ = 4*k*j := by rw [this]
        _ ≤ D0^(4*k) * (2 * X)^2 := h
        _ ≤ (3^σ)^(4*k) * (2 * X)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD0 _)
        _ = 3^(4*k*σ) * (2 * X)^2 := by rw [← pow_mul]; ring_nf
    have h2 : 3^(4*k*(j-σ)) ≤ (2 * X)^2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
    have hdlt : d < 2^d := Nat.lt_two_pow_self
    have h3 : 2 * X ≤ 3^(n+1+d) := by
      calc 2 * X = 2 * (d * 2^n) := rfl
        _ ≤ 2 * (2^d * 2^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdlt.le)
        _ = 2^(n+1+d) := by ring
        _ ≤ 3^(n+1+d) := Nat.pow_le_pow_left (by norm_num) _
    have h4 : 3^(4*k*(j-σ)) ≤ 3^(2*(n+1+d)) := by
      calc 3^(4*k*(j-σ)) ≤ (2 * X)^2 := h2
        _ ≤ (3^(n+1+d))^2 := Nat.pow_le_pow_left h3 _
        _ = 3^(2*(n+1+d)) := by rw [← pow_mul]; ring_nf
    have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).1 h4
    have : 2 * (2 * k * (j - σ)) ≤ 2 * (n + 1 + d) := by
      calc 2 * (2 * k * (j - σ)) = 4 * k * (j - σ) := by ring
        _ ≤ _ := h5
    omega
  rcases hrun with h | h
  · refine fin R h.le (hw n j Q0 R hn hj hQ0 ?_ ?_ hR1)
    · calc Q0 * 3^j ≤ X := by rw [mul_comm]; omega
        _ ≤ 2 * X := by omega
    · have : ((Q0 * 3^j : ℕ) : ℤ) - (X : ℕ) = -(R : ℤ) := by
        push_cast at hcast ⊢; linarith
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  · refine fin (3^j - R) h (hw n j (Q0+1) (3^j - R) hn hj (by omega) ?_ ?_ (by omega))
    · have : (Q0 + 1) * 3^j = 3^j * Q0 + 3^j := by ring
      omega
    · have : (((Q0 + 1) * 3^j : ℕ) : ℤ) - (X : ℕ) = ((3^j - R : ℕ) : ℤ) := by
        rw [Nat.cast_sub hRlt.le]
        push_cast at hcast ⊢; linarith
      rw [this, Int.natAbs_natCast]

/-- **Top-anchored runs of `d·2^n` sit in a top strip of height `τ + N/k + C`** (Ridout). -/
theorem exists_topAnchoredD_strip_of_ridout (hR : Literature.RidoutTwoThreeC) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : ¬ 3 ∣ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ N τ r n j : ℕ, n ≤ N → TopAnchoredD d τ r (n, j) →
      d * 2^n / 3^j < 3^(τ + N/k + C) := by
  obtain ⟨m₀, hrun⟩ := exists_run_le_of_ridout hR hd1 hd3 hk
  refine ⟨d + 1 + m₀, fun N τ r n j hnN hta => ?_⟩
  obtain ⟨j', -, σ, -, hσ, hjj', hsite, hq, hrunj'⟩ := hta
  simp only at hσ hjj' hsite hq hrunj'
  have hlt : d * 2^n < 3^(j' + τ) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at hq
    calc d * 2^n < 3^τ * 3^j' := hq
      _ = 3^(j' + τ) := by rw [pow_add, mul_comm]
  rcases Nat.lt_or_ge n m₀ with hn | hn
  · have hdlt : d < 3^d := Nat.lt_pow_self (by norm_num)
    calc d * 2^n / 3^j ≤ d * 2^n := Nat.div_le_self _ _
      _ < 3^d * 3^m₀ := Nat.mul_lt_mul_of_lt_of_le hdlt
          ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) n).trans
            (Nat.pow_le_pow_right (by norm_num) hn.le)) (by positivity)
      _ = 3^(d + m₀) := by rw [pow_add]
      _ ≤ 3^(τ + N/k + (d + 1 + m₀)) := Nat.pow_le_pow_right (by norm_num)
          (by generalize N/k = t; omega)
  rcases Nat.eq_zero_or_pos j' with hj0 | hj'1
  · -- `j' = 0`: the whole number is below `3^τ`
    rw [hj0, zero_add] at hlt
    calc d * 2^n / 3^j ≤ d * 2^n := Nat.div_le_self _ _
      _ < 3^τ := hlt
      _ ≤ 3^(τ + N/k + (d + 1 + m₀)) := Nat.pow_le_pow_right (by norm_num)
          (by generalize N/k = t; omega)
  have h3 : 3^j' ≤ d * 2^n := hsite.trans (Nat.le_mul_of_pos_left _ hd1)
  have hlen := hrun n j' σ hn hj'1 (by omega) h3 hrunj'
  have hlen' : j' - σ ≤ N/k + d + 1 := by
    by_contra hc
    push Not at hc
    have hNk : N < k * (N/k + 1) := Nat.lt_mul_div_succ N (by omega)
    have h1 : k * (N/k + d + 2) ≤ k * (j' - σ) :=
      Nat.mul_le_mul_left k (show N/k + d + 2 ≤ j' - σ by omega)
    have h2 : k * (N/k + d + 2) = k * (N/k + 1) + k * d + k := by ring
    have h3 : 2 * k * (j' - σ) = 2 * (k * (j' - σ)) := by ring
    have hkd : d ≤ k * d := Nat.le_mul_of_pos_left _ (by omega)
    rw [h3] at hlen
    rw [h2] at h1
    generalize k * (N/k + 1) = x at hNk h1
    generalize k * d = z at hkd h1
    generalize k * (j' - σ) = P at h1 hlen
    omega
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  calc d * 2^n < 3^(j' + τ) := hlt
    _ ≤ 3^(τ + N/k + (d + 1 + m₀) + j) := Nat.pow_le_pow_right (by norm_num)
        (by generalize N/k = t at hlen' ⊢; omega)

/-- **The top cut from a strip bound.**  If, for every `k`, top-anchored sites lie in a top strip
of height `τ₀(N) + N/k + C_k`, and `τ₀(N) = o(N)`, then removing top-anchored runs costs no share:
`HighOffsetZeroRunsD d σ₀ ↔ MiddleZeroRunsD d σ₀ τ₀`. -/
theorem highOffsetD_iff_middleD_of_strip {d : ℕ} (hd1 : 1 ≤ d) {σ₀ τ₀ : ℕ → ℕ}
    (hstrip : ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N r n j : ℕ, n ≤ N →
      TopAnchoredD d (τ₀ N) r (n, j) → d * 2^n / 3^j < 3^(τ₀ N + N/k + C))
    (hτ : Tendsto (fun N : ℕ => (τ₀ N : ℝ) / N) atTop (𝓝 0)) :
    HighOffsetZeroRunsD d σ₀ ↔ MiddleZeroRunsD d σ₀ τ₀ := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨r, ?_⟩
    filter_upwards [hr] with N hN
    refine le_trans ?_ hN
    have : ((twistRunSites d N r).filter fun p =>
        (3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∧
          ¬ TopAnchoredD d (τ₀ N) r p) ⊆ ((twistRunSites d N r).filter fun p =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    exact_mod_cast Finset.card_le_card this
  · intro h ε hε
    obtain ⟨r, hr⟩ := h (ε/2) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_gt (512 / ε)
    have hk0 : (0 : ℚ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by exact_mod_cast hk0
    obtain ⟨C, hC⟩ := hstrip k hk1
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (512 * C / ε)
    have hsmall : ∀ᶠ N : ℕ in atTop, (τ₀ N : ℝ) / N < ((ε / 512 : ℚ) : ℝ) :=
      (tendsto_order.1 hτ).2 _ (by exact_mod_cast (show (0 : ℚ) < ε / 512 by positivity))
    refine ⟨r, ?_⟩
    filter_upwards [hr, hsmall, eventually_ge_atTop (max N₁ 4)] with N hN hs hbig
    have h4 : 4 ≤ N := le_of_max_le_right hbig
    have hN1 : (N₁ : ℚ) ≤ N := by exact_mod_cast le_of_max_le_left hbig
    have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmass : (N : ℚ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℚ) := by
      exact_mod_cast ternary_sq_le_mass h4
    set H : ℕ := τ₀ N + N/k + C with hH
    set A := (twistRunSites d N r).filter fun p : ℕ × ℕ =>
        3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2 with hA
    set M := (twistRunSites d N r).filter fun p : ℕ × ℕ =>
        (3^(σ₀ N) ≤ (d * 2^p.1) % 3^p.2 ∧ 3^(σ₀ N) ≤ 3^p.2 - (d * 2^p.1) % 3^p.2) ∧
          ¬ TopAnchoredD d (τ₀ N) r p with hMdef
    set T := (twistRunSites d N r).filter fun p : ℕ × ℕ => TopAnchoredD d (τ₀ N) r p with hT
    have hsub : A ⊆ M ∪ T := by
      intro p hp
      simp only [hA, hMdef, hT, Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases ht : TopAnchoredD d (τ₀ N) r p
      · exact Or.inr ⟨hp.1, ht⟩
      · exact Or.inl ⟨hp.1, hp.2, ht⟩
    have hTcard : T.card ≤ N * H := by
      apply card_le_of_top_strip_d d N H hd1
      rintro ⟨n, j⟩ hp
      simp only [hT, Finset.mem_filter] at hp
      have hs' : (n, j) ∈ sites 2 3 N Set.univ := (Finset.mem_filter.1 hp.1).1
      obtain ⟨-, h2, -, -, -⟩ := (mem_sites (by norm_num)).mp hs'
      exact ⟨hs', hC N r n j h2 hp.2⟩
    -- `H ≤ 3εN/512`
    have hτq : (τ₀ N : ℚ) ≤ ε / 512 * N := by
      have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
      rw [div_lt_iff₀ hNr] at hs
      have : ((τ₀ N : ℚ) : ℝ) ≤ ((ε / 512 * N : ℚ) : ℝ) := by push_cast at hs ⊢; linarith
      exact_mod_cast this
    have hNk : ((N/k : ℕ) : ℚ) ≤ ε / 512 * N := by
      have h1 : ((N/k : ℕ) : ℚ) ≤ (N : ℚ) / k := Nat.cast_div_le
      have h2 : (N : ℚ) / k ≤ ε / 512 * N := by
        rw [div_le_iff₀ hk0]
        have : 512 < ε * k := by rw [div_lt_iff₀ hε] at hk; linarith
        nlinarith
      linarith
    have hCq : (C : ℚ) ≤ ε / 512 * N := by
      have : 512 * C < ε * N₁ := by rw [div_lt_iff₀ hε] at hN₁; linarith
      nlinarith
    have hHq : (H : ℚ) ≤ 3 * (ε / 512) * N := by
      rw [hH]; push_cast; linarith
    have hTq : (T.card : ℚ) ≤ 3 * ε / 8 * (sites 2 3 N Set.univ).card := by
      have h1 : (T.card : ℚ) ≤ N * H := by exact_mod_cast hTcard
      have h2 : (N : ℚ) * H ≤ N * (3 * (ε / 512) * N) :=
        mul_le_mul_of_nonneg_left hHq hNpos.le
      nlinarith
    have hAq : (A.card : ℚ) ≤ M.card + T.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsites : (0 : ℚ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
    have hMq : (M.card : ℚ) ≤ ε / 2 * (sites 2 3 N Set.univ).card := hN
    show ((A.card : ℕ) : ℚ) ≤ ε * (sites 2 3 N Set.univ).card
    nlinarith

/-- `logCut 1 N = o(N)`. -/
theorem tendsto_logCut_one_div :
    Tendsto (fun N : ℕ => (logCut 1 N : ℝ) / N) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) (tendsto_logCut 1)
  have hL : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have h0 : (0 : ℝ) ≤ logCut 1 N := Nat.cast_nonneg _
  rcases (Nat.cast_nonneg N : (0:ℝ) ≤ N).eq_or_lt with hN | hN
  · rw [← hN]; simp
  apply div_le_div_of_nonneg_right _ hN.le
  rw [pow_one]
  nlinarith

/-- For `3 ∤ d`: `TwistZeroRuns d ↔ MiddleZeroRunsD d (logCut 2) (logCut 1)`, from Ridout. -/
theorem twistZeroRuns_iff_middleD_of_ridout (hR : Literature.RidoutTwoThreeC) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : ¬ 3 ∣ d) :
    TwistZeroRuns d ↔ MiddleZeroRunsD d (logCut 2) (logCut 1) := by
  rw [twistZeroRuns_iff_highOffsetD hd1 hd3 (σ₀ := logCut 2) (tendsto_logCut 2)]
  refine highOffsetD_iff_middleD_of_strip hd1 (fun k hk => ?_) tendsto_logCut_one_div
  obtain ⟨C, hC⟩ := exists_topAnchoredD_strip_of_ridout hR hd1 hd3 hk
  exact ⟨C, fun N r n j hn hta => hC N (logCut 1 N) r n j hn hta⟩

/-- **The lane's headline with Ridout in place of Matveev.**  Under A2 and Ridout's theorem,
word decay for `C₃` is exactly decay of the middle runs of every `d·2^n`, `d` prime to `6`, with
the same cuts as `siteWordDecay_iff_middleZeroRuns`.  So that headline holds under A2 with either
cited archimedean input, and the Matveev transcription is not load-bearing. -/
@[blueprint (title := "Under A2 and Ridout's theorem, ternary word decay for powers of two is decay of the middle runs of d·2^n")]
theorem siteWordDecay_iff_middleZeroRuns_of_ridout (hF : FurstenbergAtomlessRigidity)
    (hR : Literature.RidoutTwoThreeC) :
    SiteWordDecay ↔ ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → MiddleZeroRunsD d (logCut 2) (logCut 1) := by
  rw [siteWordDecay_iff_twistZeroRuns hF]
  have h3 : ∀ d : ℕ, Nat.Coprime d 6 → ¬ 3 ∣ d := by
    intro d hc h3
    have : Nat.Coprime 3 6 := Nat.Coprime.coprime_dvd_left h3 hc
    exact absurd this (by decide)
  constructor
  · intro h d hd hc
    exact (twistZeroRuns_iff_middleD_of_ridout hR hd (h3 d hc)).1 (h d hd hc)
  · intro h d hd hc
    exact (twistZeroRuns_iff_middleD_of_ridout hR hd (h3 d hc)).2 (h d hd hc)

/-- The `c = 1` instance used by `ConjecturePoolRidout` follows from the bounded-cofactor one. -/
theorem ridoutTwoThree_of_C (hR : Literature.RidoutTwoThreeC) : Literature.RidoutTwoThree := by
  intro μ κ hμ0 hμ1 hμκ
  refine ((hR 1 μ κ hμ0 hμ1 hμκ).image fun x => (x.2.1, x.2.2)).subset ?_
  rintro ⟨a, q⟩ ⟨Q, j, hq, hQ, hle, hlt⟩
  simp only at hq hle hlt
  refine ⟨(1, a, q), ⟨le_rfl, le_rfl, Q, j, hq, ?_, hle, ?_⟩, rfl⟩
  · simp only [one_mul]
    rw [hq]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hQ))
      (Nat.Coprime.pow _ _ (by norm_num))
  · simpa using hlt

end NormalNumbers.ConjecturePoolDigits
