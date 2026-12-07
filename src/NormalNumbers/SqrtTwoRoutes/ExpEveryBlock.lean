/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpCorridor

/-!
# Dyadic roots of `e`: a three-prime cover and every single block

Read `../../../MAZE.md` (row "Dyadic roots of e: three-prime cover").

One prime
`q ∈ {3, 5, 17}`, chosen by `L mod 8` alone (`3` for even `L`, `5` for `L ≡ 1 mod 4`, `17` for
`L ≡ 3 mod 4`), avoids **every** Taylor numerator `numer (2^L) j` (`prime_cover`; a finite
`decide` table over one period of `numer mod q` in `j`, `ExpCRT.numer_mod_periodic`).  So every
cutoff is good, and every single block `[jL, (j+1)L)` with `j ≥ j₀` and `K j! ≤ L` has every word at
frequency within `ε` of `2^-|w|` (`every_block`).

**POSITIVE (family statement, single blocks, uniform in the word).**  Nothing for a fixed number:
`L` is tied to `j` through `K j! ≤ L`; nothing for `e` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpEveryBlock
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open ExpCutoff ExpCRT ExpPrime ExpPrefixAll ExpCorridor Finset

private def primeFor (r : ℕ) := if r%2=0 then 3 else if r%4=1 then 5 else 17

private theorem numer_congr {A B p : ℕ} (hab : A ≡ B [MOD p]) (j : ℕ) :
    numer A j ≡ numer B j [MOD p] := by
  induction j with
  | zero => rfl
  | succ j ih => exact Nat.ModEq.add_left 1 ((hab.mul_left (j+1)).mul ih)

private theorem prime_choices (r : ℕ) :
    primeFor r = 3 ∨ primeFor r = 5 ∨ primeFor r = 17 := by
  unfold primeFor
  split
  · exact Or.inl rfl
  · split <;> simp

/-- One prime, chosen solely by L modulo eight, avoids all Taylor numerators. -/
theorem prime_cover (L : ℕ) : ∃ q : ℕ, (q=3 ∨ q=5 ∨ q=17) ∧
    ∀ j, Nat.Coprime (numer (2^L) j) q := by
  let r : Fin 8 := ⟨L%8,Nat.mod_lt _ (by decide)⟩
  let q := primeFor r.val
  have choices := prime_choices r.val
  change q=3 ∨ q=5 ∨ q=17 at choices
  have hq : q.Prime := by rcases choices with h|h|h <;> rw [h] <;> decide
  have hc : 2^8 ≡ 1 [MOD q] := by rcases choices with h|h|h <;> rw [h] <;> decide
  have hp : 2^L ≡ 2^r.val [MOD q] := calc
    2^L = 2^r.val * (2^8)^(L/8) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^r.val * 1^(L/8) [MOD q] := (hc.pow (L/8)).mul_left _
    _ = _ := by simp
  have tab : ∀ i : Fin 8, ∀ t : Fin (primeFor i.val),
      numer (2^i.val) t.val % primeFor i.val ≠ 0 := by decide
  refine ⟨q,choices,fun j => ?_⟩
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
    (numer_congr hp j), numer_mod_periodic _ _ j hq.pos]
  exact tab r ⟨j%q,Nat.mod_lt _ hq.pos⟩

private theorem exp_bound (k : ℕ) : 34*(k+7) ≤ 3^(k+6) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+6=(k+6)+1 by omega,pow_succ]
    omega

open Classical in
/-- Individual length-L blocks have uniformly accurate word frequencies for every L and
every sufficiently large cutoff j satisfying the factorial budget. -/
theorem every_block (ε : ℝ) (hε : 0 < ε) :
    ∃ j₀ K : ℕ, 0 < K ∧ ∀ j L : ℕ, j₀ ≤ j → K*j.factorial ≤ L →
      ∀ w : List ℕ, (∀ z ∈ w, z < 2) →
      let c : ℝ := ((range L).filter fun v => OccursAt 2 (Real.exp (1/2^L)) w (j*L+v)).card
      |c-(L:ℝ)/2^w.length| ≤ ε*L := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8/ε)
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε)
  have hK0 : 0 < K := by
    have : (0:ℝ) < (K:ℝ) := lt_trans (by positivity) hK
    exact_mod_cast this
  refine ⟨34*(c0 3+c0 5+c0 17+n+7), K, hK0, fun j L hj hL w hw => ?_⟩
  obtain ⟨q,choices,hunit⟩ := prime_cover L
  have hq : q.Prime := by rcases choices with e|e|e <;> rw [e] <;> decide
  have hq3 : 3 ≤ q := by rcases choices with e|e|e <;> omega
  have hq17 : q ≤ 17 := by rcases choices with e|e|e <;> omega
  have hval : c0 q ≤ c0 3+c0 5+c0 17 := by rcases choices with e|e|e <;> rw [e] <;> omega
  let h := j/34
  have hh : 6 ≤ h := by dsimp [h]; omega
  have hh' := exp_bound (h-6)
  rw [Nat.sub_add_cancel hh] at hh'
  have hj3 : j ≤ 3^h := by dsimp [h] at *; omega
  have hjh : j ≤ q^h := hj3.trans (Nat.pow_le_pow_left hq3 _)
  have hva : j/17 ≤ aq q j :=
    (Nat.div_le_div_left hq17 hq.pos).trans (aq_ge q j hq)
  have good : c0 q+h+n ≤ aq q j := by dsimp [h]; omega
  have hb := block_freq_q w hw q j h L n hq (by omega) (by omega) hjh good (hunit j)
  have hcb := blockCq_le q j h hq (by omega)
  have hf := fact_big 17 j (by omega)
  have hbound := Nat.mul_le_mul_right j (show q+2 ≤ 17+2 by omega)
  have bcost : blockCq q j h ≤ 2*j.factorial := by omega
  have cost : (blockCq q j h : ℝ) ≤ (ε/2)*L := by
    have hbig := (div_lt_iff₀ hε).mp hK
    have hfpos : (0:ℝ) ≤ j.factorial := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbig.le hfpos
    have hlr : (K:ℝ)*j.factorial ≤ L := by exact_mod_cast hL
    have hh2 := mul_le_mul_of_nonneg_left hlr hε.le
    have hc' : (blockCq q j h : ℝ) ≤ 2*j.factorial := by exact_mod_cast bcost
    nlinarith only [hmul,hh2,hc']
  have rate : (4:ℝ)/3^n ≤ ε/2 := by
    have hpow : (n:ℝ) < 3^n := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 3) (n:=n)
    have hg := (div_lt_iff₀ hε).mp (hn.trans hpow)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr := mul_le_mul_of_nonneg_left rate (show (0:ℝ) ≤ L by positivity)
  dsimp only
  rw [abs_le]
  constructor <;> linarith [hb.1,hb.2]

end NormalNumbers.SqrtTwoRoutes.ExpEveryBlock
