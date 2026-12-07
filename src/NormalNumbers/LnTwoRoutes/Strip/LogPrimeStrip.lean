/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Screen
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Wronskian of the ln 2 Padé forms (`PadeWronskian`) and the odd-prime strip obstruction.
-/

namespace NormalNumbers.LnTwoRoutes.Strip
open NormalNumbers.LnTwoRoutes

abbrev A (n : ℕ) := (padePair n).1
abbrev B (n : ℕ) := (padePair n).2

theorem wronskian : PadeWronskian := by
  intro n
  induction n with
  | zero => norm_num [padePair]
  | succ n ih =>
    push_cast
    change A (n+1)*B (n+2)-A (n+2)*B (n+1)=2/((n:ℚ)+1+1)
    change A n*B (n+1)-A (n+1)*B n=2/((n:ℚ)+1) at ih
    simp only [A,B,padePair] at ⊢
    field_simp at ih ⊢
    linear_combination ((n:ℚ)+2)*ih

private def localInts (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | padicNorm p q≤1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb := padicNorm.nonarchimedean.trans (max_le ha hb)
  neg_mem' ha := by simpa only [Set.mem_ofPred_eq,padicNorm.neg] using ha
  mul_mem' {a b} ha hb := by
    change padicNorm p (a*b)≤1
    rw [padicNorm.mul]
    exact mul_le_one₀ ha (padicNorm.nonneg _) hb

private theorem divide_mem {p m : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : q∈localInts p) (hm : ¬ p ∣ m) : q/(m:ℚ)∈localInts p := by
  have hu : padicNorm p (m:ℚ)=1 := by
    have := (padicNorm.int_eq_one_iff (p := p) (m:ℤ)).2 (by exact_mod_cast hm)
    exact_mod_cast this
  change padicNorm p (q/(m:ℚ))≤1
  rw [padicNorm.div,hu,div_one]; exact hq

private def step (n : ℕ) (a b : ℚ) : ℚ :=
  (3*(2*(n+1)+1)*b-(n+1)*a)/(n+2)

private theorem step_mem {p n : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a∈localInts p) (hb : b∈localInts p) (hd : ¬p ∣ n+2) :
    step n a b∈localInts p := by
  let R := localInts p
  have hnat (k : ℕ) : (k:ℚ)∈R := natCast_mem R k
  have h1 : (n:ℚ)+1∈R := R.add_mem (hnat n) R.one_mem
  have h3 : (3:ℚ)*(2*(n+1)+1)∈R :=
    R.mul_mem (hnat 3) (R.add_mem (R.mul_mem (hnat 2) h1) R.one_mem)
  simpa only [Nat.cast_add,Nat.cast_ofNat,step] using
    divide_mem (R.sub_mem (R.mul_mem h3 hb) (R.mul_mem h1 ha)) hd

private theorem small_B (p n : ℕ) [hp : Fact p.Prime] (hn : n<p) : B n∈localInts p := by
  induction n using Nat.twoStepInduction with
  | zero => exact (localInts p).zero_mem
  | one => exact natCast_mem (localInts p) 2
  | more n h1 h2 =>
    apply step_mem (h1 (by omega)) (h2 (by omega))
    exact Nat.not_dvd_of_pos_of_lt (by omega) hn

private def wedge (p n : ℕ) := B p*A n-A p*B n

private theorem wedge_step (p n : ℕ) : wedge p (n+2)=step n (wedge p n) (wedge p (n+1)) := by
  unfold wedge
  change _ * step n _ _ - _ * step n _ _ = _
  unfold step
  ring

private theorem strip_wedge (p j : ℕ) [hp : Fact p.Prime] (hj : j<p) :
    wedge p (p+j)∈localInts p := by
  induction j using Nat.twoStepInduction with
  | zero => simp [wedge,mul_comm]
  | one =>
    have he := wronskian p
    change A p*B (p+1)-A (p+1)*B p=2/((p:ℚ)+1) at he
    have hh : wedge p (p+1) = -((2:ℚ)/(p+1)) := by unfold wedge; linarith
    rw [hh]
    apply (localInts p).neg_mem
    have hnd : ¬p ∣ p+1 := by
      rw [Nat.dvd_add_right (dvd_refl p)]; exact hp.out.not_dvd_one
    simpa using divide_mem (show (2:ℚ)∈localInts p from natCast_mem _ 2) hnd
  | more j h1 h2 =>
    rw [show p+(j+2)=(p+j)+2 by omega, wedge_step]
    apply step_mem (h1 (by omega)) (h2 (by omega))
    rw [show p+j+2=p+(j+2) by omega,Nat.dvd_add_right (dvd_refl p)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj

/-- A prime strip obstructs arbitrary signed integer combinations, at any cost.
Only p-integrality of two adjacent first coefficients is needed. -/
theorem prime_strip {p n w : ℕ} (hp : p.Prime) (hodd : 2<p)
    (hlo : p≤n) (hhi : n+w≤2*p)
    (hA : padicNorm p (A p)≤1) (hprev : padicNorm p (A (p-1))≤1) :
    ¬ DyadicSynthesis n w := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := localInts p
  change A p∈R at hA
  change A (p-1)∈R at hprev
  rintro ⟨u,m,z,ha,hb⟩
  have hsum : (∑ j ∈ Finset.range w, (u j:ℚ)*wedge p (n+j))∈R := by
    apply R.sum_mem
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := strip_wedge p (n+j-p) (by omega)
    rw [show p+(n+j-p)=n+j by omega] at h
    exact R.mul_mem (intCast_mem R _) h
  have hidentity : (∑ j ∈ Finset.range w, (u j:ℚ)*wedge p (n+j)) =
      B p*(2:ℚ)^m-A p*z := by
    rw [← ha,← hb,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    unfold wedge A B; ring
  rw [hidentity] at hsum
  have hbp2 : B p*(2:ℚ)^m∈R := by
    have := R.add_mem hsum (R.mul_mem hA (intCast_mem R z))
    simpa only [sub_add_cancel] using this
  have hnd : ¬p ∣ 2^m := fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hodd) (hp.dvd_of_dvd_pow h)
  have hbp : B p∈R := by
    have h := divide_mem hbp2 hnd
    push_cast at h; simpa using h
  have hlast : p-1+1=p := by omega
  have he := wronskian (p-1)
  change A (p-1)*B (p-1+1)-A (p-1+1)*B (p-1) = 2/((p-1:ℕ)+1:ℚ) at he
  have hreal : ((p-1:ℕ):ℚ)+1=p := by exact_mod_cast hlast
  rw [hlast,hreal] at he
  have bad := R.sub_mem (R.mul_mem hprev hbp) (R.mul_mem hA (small_B p (p-1) (by omega)))
  rw [he] at bad
  change padicNorm p (2/(p:ℚ))≤1 at bad
  have hunit : padicNorm p (2:ℚ)=1 := by
    have h := (padicNorm.int_eq_one_iff (p := p) (2:ℤ)).2 (by
      exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hodd))
    simpa using h
  rw [padicNorm.div,hunit,padicNorm.padicNorm_p hp.one_lt,div_inv_eq_mul,one_mul] at bad
  exact (not_le_of_gt (by exact_mod_cast hp.one_lt : (1:ℚ)<p)) bad

end NormalNumbers.LnTwoRoutes.Strip
