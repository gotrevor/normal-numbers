/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicBlocks
import Mathlib.Data.Nat.Prime.Basic
import NormalNumbers.SqrtTwoRoutes.TrioLanguageWords

/-!
# No extreme constant run in `√2`: a digit change in every `[s, 2s - 1)`

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
Unconditional and elementary; no Ramanujan–Nagell input.
* **`dyadic_separation`**: for every integer `X` and `s ≥ 3`, `2 < 2^s |X - 2^s √2|` (a distance
  `≤ 2` forces norm `|X² - 2·4^s| ≤ 6`; residues leave `1, 4`, and factoring rules both out).
* **`change_in_window`**: for every `s ≥ 3` some `j ≥ s` with `j + 1 < 2s - 1` has adjacent
  fractional binary digits of `√2` that differ.
* **`cutoff`**: the period-one, `C = 2` near-miss never starts at `s ≥ 3`.
Contrast `KempnerBlockCount.power_block`: `K` has this extreme period-one event at every
power-of-two start `≥ 2`.  A guaranteed switch, not a recurring `11`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExtremeConstantRun
open PeriodicBlocks

private theorem phase (t : ℕ) : (2 : ZMod 48)^(2*(t+3)+1) = 32 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2*(t+1+3)+1=2*(t+3)+1+2 by omega,pow_add,ih]
    decide

theorem norm_candidates {s : ℕ} (hs : 3 ≤ s) {X D : ℤ}
    (eqn : X^2=2^(2*s+1)+D) (bound : |D|<16) : D = -7 ∨ D=1 ∨ D=4 := by
  have lab : ∀ a : ZMod 48, ∀ d : Fin 31,
      a^2 = 32 + ((d.val : ZMod 48)-15) → d.val=8 ∨ d.val=16 ∨ d.val=19 := by decide +kernel
  have bounds := abs_lt.mp bound
  let d : Fin 31 := ⟨(D+15).toNat,by omega⟩
  have hd : (d.val:ℤ) = D+15 := by dsimp [d]; omega
  have hmod := congrArg (fun z : ℤ => (z : ZMod 48)) eqn
  push_cast at hmod
  have hs' := phase (s-3)
  rw [show s-3+3=s by omega] at hs'
  rw [hs'] at hmod
  have hd' := congrArg (fun z : ℤ => (z : ZMod 48)) hd
  push_cast at hd'
  have := lab (X:ZMod 48) d (by rw [hd']; simpa using hmod)
  omega

private theorem split_power {v a n : ℕ} (ha : 0<a) (h : v^2=2^n+a^2) :
    v ≤ 3*a := by
  have hp : 0 < (2:ℕ)^n := by positivity
  have hva : a<v := by nlinarith
  have hsub : v-a+a=v := by omega
  have fac : (v-a)*(v+a)=2^n := by nlinarith [congrArg (fun z : ℕ => z*z) hsub]
  have h₁ : v-a ∣ 2^n := ⟨v+a,fac.symm⟩
  have h₂ : v+a ∣ 2^n := ⟨v-a,by rw [←fac,mul_comm]⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₁
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₂
  have hij : i<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have hk := Nat.pow_le_pow_right (n:=2) (by decide) (show i+1≤j by omega)
  rw [pow_succ] at hk
  omega

open TriplePin TwoFrequency

/-- Using the full constant word gains one binary place over block_close at period one. -/
theorem constant_close {x : ℝ} {s k : ℕ} (hb : PerBlock x 1 s (s+1+k)) :
    ∃ X : ℤ, |(X:ℝ)-2^s*x| * 2^(k+1) ≤ 1 := by
  let b := dg x s
  have hb1 := dg_le x s
  have same (j : ℕ) (hj : j < k+1) : dg x (s+j) = b := by
    induction j with
    | zero => simp [b]
    | succ j ih => exact (hb (s+j) (by omega) (by omega)).symm.trans (ih (by omega))
  have run (j : ℕ) (hj : j ≤ k+1) :
      2^j * (orb x s - b) = orb x (s+j) - b := by
    induction j with
    | zero => simp
    | succ j ih =>
      have st := TrioMaskWords.pow_orb_split x 1 (s+j)
      rw [TrioLanguageWords.qk_one,same j (by omega)] at st
      rw [pow_succ, mul_right_comm, ih (by omega)]
      norm_num at st
      rw [← Nat.add_assoc]
      linarith
  let X := ⌊(2:ℝ)^s*x⌋ + (b:ℤ)
  refine ⟨X,?_⟩
  have e : (X:ℝ)-2^s*x = -(orb x s-b) := by
    simp only [X,orb,Int.fract,Int.cast_add,Int.cast_natCast]; ring
  rw [e,abs_neg,mul_comm,← abs_of_pos (by positivity : 0 < (2:ℝ)^(k+1)),← abs_mul,run _ le_rfl]
  have lo := WindowedBlock.orb_nonneg x (s+(k+1))
  have hi := WindowedBlock.orb_lt_one x (s+(k+1))
  have hbr : (b:ℝ) ≤ 1 := by exact_mod_cast hb1
  exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) b]⟩

/-- A dyadic approximation bound uniform in the integer numerator. -/
theorem dyadic_separation (X : ℤ) {s : ℕ} (hs : 3 ≤ s) :
    2 < |(X:ℝ)-2^s*Real.sqrt 2| * 2^s := by
  by_contra! hclose
  let Y : ℤ := 2^s
  let D := X^2-2*Y^2
  let E : ℝ := (X:ℝ)-Y*Real.sqrt 2
  have hY : (8:ℤ) ≤ Y := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 3 ≤ s by omega)
  have hYr : (8:ℝ) ≤ Y := by exact_mod_cast hY
  have hYeq : (Y:ℝ) = 2^s := by simp [Y]
  have he2 : |E| * (Y:ℝ) ≤ 2 := by simpa only [E,hYeq] using hclose
  have he1 : |E| ≤ 1 := by nlinarith [abs_nonneg E]
  have rt : Real.sqrt 2 < 23/16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have scaled : 2*((Y:ℝ)*Real.sqrt 2) < (23/8)*(Y:ℝ) := by
    nlinarith [mul_pos (show 0<(Y:ℝ) by linarith) (sub_pos.mpr rt)]
  have yrt : 0 ≤ (Y:ℝ)*Real.sqrt 2 := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have sum_lt : |(X:ℝ)+Y*Real.sqrt 2| < 3*(Y:ℝ) := by
    have ep := abs_le.mp he1
    dsimp [E] at ep
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have de : (D:ℝ) = E*((X:ℝ)+Y*Real.sqrt 2) := by
    dsimp [D,E]; push_cast; nlinarith [congrArg (fun z : ℝ => (Y:ℝ)^2*z) sq]
  have dsmall : |(D:ℝ)| ≤ 6 := by
    rw [de,abs_mul]
    exact (mul_le_mul_of_nonneg_left sum_lt.le (abs_nonneg _)).trans (by linarith)
  have db : |D| ≤ 6 := by exact_mod_cast dsmall
  have eqn : X^2=2^(2*s+1)+D := by
    dsimp [D,Y]; rw [pow_succ (2:ℤ) (2*s), mul_comm 2 s,pow_mul]; ring
  rcases norm_candidates (by omega) eqn (by omega) with e|e|e
  · rw [e] at db; norm_num at db
  all_goals
    let v := X.natAbs
    have hv : (v:ℤ)^2=X^2 := by simp [v,sq_abs]
    have main := hv.trans eqn
    rw [e] at main
    have big : 128 ≤ (2:ℕ)^(2*s+1) :=
      Nat.pow_le_pow_right (n:=2) (by decide) (show 7≤2*s+1 by omega)
  · have eq : v^2=2^(2*s+1)+1^2 := by norm_num; exact_mod_cast main
    have := split_power (a:=1) (by decide) eq
    nlinarith
  · have eq : v^2=2^(2*s+1)+2^2 := by norm_num; exact_mod_cast main
    have := split_power (a:=2) (by decide) eq
    nlinarith

/-- In the fractional binary expansion of sqrt 2 (first bit indexed 0), no
constant run of length s-1 or longer starts at s≥3. -/
theorem cutoff {s k : ℕ} (hk : s ≤ k+2)
    (hb : PerBlock (Real.sqrt 2) 1 s (s+1+k)) : s ≤ 2 := by
  by_contra! hs
  obtain ⟨X,hc⟩ := constant_close hb
  have sep := dyadic_separation X (by omega : 3 ≤ s)
  have hy' : (2:ℝ)^s ≤ 2^(k+1)*2 := by
    rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) hk
  have hle := mul_le_mul_of_nonneg_left hy' (abs_nonneg ((X:ℝ)-2^s*Real.sqrt 2))
  linarith

/-- Explicit digit consequence with the fractional bits numbered starting from zero. -/
theorem change_in_window (s : ℕ) (hs : 3 ≤ s) : ∃ j, s ≤ j ∧ j+1 < 2*s-1 ∧
    dg (Real.sqrt 2) j ≠ dg (Real.sqrt 2) (j+1) := by
  by_contra! same
  have block : PerBlock (Real.sqrt 2) 1 s (s+1+(s-2)) :=
    fun j hj he => same j hj (by omega)
  have := cutoff (by omega : s ≤ s-2+2) block
  omega

end NormalNumbers.SqrtTwoRoutes.ExtremeConstantRun
