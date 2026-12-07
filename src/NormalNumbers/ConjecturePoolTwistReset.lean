/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolDigits

namespace NormalNumbers.ConjecturePoolDigits.TwistReset

/-- Highest site index in the ternary row of exponent n. -/
def height (n : ℕ) := Nat.log 3 (2^n)

private theorem height_add (s t : ℕ) : height s + height t ≤ height (s+t) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity)) (Nat.pow_log_le_self 3 (by positivity))

private theorem height_mono : Monotone height :=
  fun _ _ h => Nat.log_monotone (Nat.pow_le_pow_right (by decide) h)

/-- These are exactly the sites where the twist's rational circle representative is < 3⁻ʳ.
The natural number c represents the twist modulo 3 raised to the maximum height. -/
noncomputable def nearZero (c N r : ℕ) : Finset (ℕ × ℕ) :=
  (sites 2 3 N Set.univ).filter fun p => 3^r * ((c*2^p.1) % 3^p.2) < 3^p.2

/-- A small twist residue forces a rectangle of near-zero values in the following T rows. -/
theorem small_residue_count {a c k T M : ℕ} (r : ℕ) (ha : a ≤ 3^M)
    (hc : c*2^k ≡ a [MOD 3^height (k+T)]) :
    T*(height k-(M+r)) ≤ (nearZero c (k+T) r).card := by
  classical
  let box := Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r))
  have h := Finset.card_le_card_of_injOn (s := box) (t := nearZero c (k+T) r)
    (fun p : ℕ × ℕ => (k+p.1,M+height p.1+r+p.2)) (by
      rintro ⟨t,i⟩ hp
      change (t,i) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r)) at hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      let j := M+height t+r+i
      have hj : j ≤ height (k+t) := by
        have := height_add k t
        dsimp [j]
        omega
      have hkt : k+t ≤ k+T := by omega
      have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hj.trans (height_mono hkt))) hc).mul_right (2^t)
      have ht : a*2^t < 3^(M+(height t+1)) := by
        rw [pow_add]
        exact (Nat.mul_le_mul_right _ ha).trans_lt
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)) (by positivity))
      have hsmall : a*2^t < 3^j := ht.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
      have hres : c*2^(k+t) % 3^j = a*2^t := by
        simpa only [Nat.ModEq, pow_add, ← Nat.mul_assoc, Nat.mod_eq_of_lt hsmall] using hmod
      apply Finset.mem_filter.mpr
      refine ⟨(mem_sites (by decide)).2 ⟨by omega, hkt, by dsimp [j] at *; omega,
        Nat.pow_le_of_le_log (by positivity) hj, Set.mem_univ _⟩, ?_⟩
      change 3^r * ((c*2^(k+t)) % 3^j) < 3^j
      rw [hres]
      calc
        _ < 3^r * 3^(M+(height t+1)) := Nat.mul_lt_mul_of_pos_left ht (by positivity)
        _ = 3^(r+(M+(height t+1))) := (pow_add ..).symm
        _ ≤ 3^j := Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)) (by
      rintro ⟨t,i⟩ _ ⟨s,l⟩ _ he
      simp only [Prod.mk.injEq] at he
      have : t = s := by omega
      subst s
      simp_all)
  simpa [box, Finset.card_product, Nat.card_Icc] using h

/-- Specialization to a twist matching the inverse of 2ᵏ through the last row. -/
theorem reset_count {c k : ℕ} (r : ℕ) (hc : c*2^k ≡ 1 [MOD 3^height (2*k)]) :
    k*(height k-r) ≤ (nearZero c (2*k) r).card := by
  simpa [two_mul] using small_residue_count (M := 0) (k := k) (T := k) r
    (show 1 ≤ 3^0 by decide) (by simpa [two_mul] using hc)

/-- Pair the rows n and 2k+1−n.  Their lengths sum to at most height (2k+1). -/
theorem full_count_le (k : ℕ) :
    (sites 2 3 (2*k) Set.univ).card ≤ k*height (2*k+1) := by
  classical
  let H := height (2*k+1)
  let foldRow := fun p : ℕ × ℕ =>
    if p.1 ≤ k then p else (2*k+1-p.1, H+1-p.2)
  have hdata {n j : ℕ} (hp : (n,j) ∈ sites 2 3 (2*k) Set.univ) :
      1 ≤ n ∧ n ≤ 2*k ∧ 1 ≤ j ∧ j ≤ height n ∧ j ≤ H := by
    obtain ⟨hn,hn',hj,hpow,_⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
    have hlen : j ≤ height n := Nat.le_log_of_pow_le (by decide) hpow
    exact ⟨hn,hn',hj,hlen,hlen.trans (height_mono (by omega))⟩
  have hpair {n : ℕ} (hn : n ≤ 2*k) : height n + height (2*k+1-n) ≤ H := by
    have hsum : n+(2*k+1-n) = 2*k+1 := by omega
    simpa only [hsum] using height_add n (2*k+1-n)
  have h := Finset.card_le_card_of_injOn (t := Finset.Icc 1 k ×ˢ Finset.Icc 1 H) foldRow (by
    rintro ⟨n,j⟩ hp
    have hh := hdata hp
    simp only [foldRow]
    split <;> simp <;> omega) (by
    rintro ⟨n,j⟩ hp ⟨m,i⟩ hq he
    have hn := hdata hp
    have hm := hdata hq
    have hleft := hpair hn.2.1
    have hright := hpair hm.2.1
    simp only [foldRow] at he
    split at he <;> split at he <;> simp only [Prod.mk.injEq] at he ⊢
    all_goals grind)
  simpa [Finset.card_product, Nat.card_Icc, H] using h

end NormalNumbers.ConjecturePoolDigits.TwistReset
