/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JunctionCriterion

/-!
# How many multipliers cross the `{1, 3}` junction: all but Fibonacci-many

Read `JunctionCriterion.lean` and `FiniteHeightMenu.lean`.

`FiniteHeightMenu.classify`: adding a third multiplier `m` to `{1, 3}` lowers the optimal height
coefficient from `3` to `1` exactly when `m` crosses (`JunctionCriterion.crosses`), i.e.
`m ≡ 5 (mod 6)` or `binary(⌊m/3⌋)` contains `11` (`JunctionCriterion.binary_test`).

* `clean v`: `binary(v)` omits `11`.  `bad_iff`: `m` fails to cross iff `m % 6 ≠ 5` and
  `clean (m/3)`.
* `counts`: below `2^k` there are `fib (k+2)` clean numbers, `fib (k+1)` of them even.
* **`missing_count`**: among `0 ≤ m < 3·2^k` exactly `fib (k+4)` do not cross.
* `log_bound`: `(log₄ X + 3) · misses X ≤ 27 X`.  **`density_zero`**: the non-crossing multipliers
  have natural density `0` (a limit over every integer cutoff).
* `useful_count`, `twenty_bit_scale`: `3·2^k − fib (k+4)` multipliers cross; at `k = 20`, that is
  `3,099,360` of `3,145,728`, by the theorem rather than by enumeration.

**Weight.**  A counting corollary of the finite-menu criterion: almost every third multiplier
lowers the `{1, 3}` height coefficient to `1`.  The additive window constant depends on the
multiplier; no uniform search time is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiplierCount
open JunctionCriterion

/-- A nonnegative integer whose binary expansion omits 11. -/
def clean (v : ℕ) : Prop := ∀ k : ℕ, v / 2^k % 4 < 3

theorem bad_iff (m : ℕ) : ¬crosses m ↔ m%6≠5 ∧ clean (m/3) := by
  rw [binary_test,not_or]
  apply and_congr_right
  intro _
  simp only [not_exists,not_le,clean]
  apply forall_congr'
  intro k
  have pk := Nat.two_pow_pos k
  rw [mul_comm 4 (2^k), ← Nat.mod_mul_right_div_self (m/3) (2^k) 4]
  exact (Nat.div_lt_iff_lt_mul pk).symm

theorem child {r : ℕ} (hr : r<2) (v : ℕ) :
    clean (2*v+r) ↔ clean v ∧ (v%2=0 ∨ r=0) := by
  have bit : (2*v+r)%4<3 ↔ v%2=0 ∨ r=0 := by omega
  have shift (k : ℕ) : (2*v+r)/2^(k+1)=v/2^k := by
    rw [pow_succ, mul_comm (2^k), ←Nat.div_div_eq_div_mul, show (2*v+r)/2=v by omega]
  constructor
  · intro all
    exact ⟨fun k => by simpa [shift] using all (k+1),bit.mp (by simpa using all 0)⟩
  · rintro ⟨all,lo⟩ (_|k)
    · simpa using bit.mpr lo
    · rw [shift]; exact all k

theorem pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), f i = ∑ i ∈ Finset.range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    omega

theorem triples (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (3*n), f i =
    ∑ i ∈ Finset.range n, (f (3*i)+f (3*i+1)+f (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,ih]
    omega

noncomputable section
open Classical

def allCount (k : ℕ) := ∑ v ∈ Finset.range (2^k), if clean v then 1 else 0
def evenCount (k : ℕ) := ∑ v ∈ Finset.range (2^k), if clean v ∧ v%2=0 then 1 else 0

theorem counts (k : ℕ) : allCount k=Nat.fib (k+2) ∧ evenCount k=Nat.fib (k+1) := by
  induction k with
  | zero =>
    have h : clean 0 := by intro k; simp
    unfold allCount evenCount
    norm_num only [pow_zero,Finset.sum_range_one, h, and_true, true_and, if_true, Nat.zero_mod,
      Nat.fib]
  | succ k ih =>
    have stepA : allCount (k+1)=allCount k+evenCount k := by
      unfold allCount evenCount
      rw [pow_succ,mul_comm (2^k),pairs,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [show 2*v=2*v+0 by omega, child (by decide : 0<2),child (by decide : 1<2)]
      simp
    have stepE : evenCount (k+1)=allCount k := by
      unfold evenCount allCount
      rw [pow_succ,mul_comm (2^k),pairs]
      apply Finset.sum_congr rfl
      intro v _
      have a := child (by decide : 0<2) v
      have b := child (by decide : 1<2) v
      simp only [Nat.add_zero] at a
      simp [a,b,show (2*v+1)%2=1 by omega]
    refine ⟨?_,by rw [stepE,ih.1]⟩
    rw [stepA,ih.1,ih.2,@Nat.fib_add_two (k+1)]
    exact Nat.add_comm _ _

/-- Exact number of multipliers below 3·2^k that fail the crossing test. -/
theorem missing_count (k : ℕ) :
    ((Finset.range (3*2^k)).filter (fun m => ¬crosses m)).card=Nat.fib (k+4) := by
  classical
  rw [Finset.card_filter,triples]
  have terms (v : ℕ) :
      (if ¬crosses (3*v) then 1 else 0)+(if ¬crosses (3*v+1) then 1 else 0)+
      (if ¬crosses (3*v+2) then 1 else 0) =
      (if clean v then 1 else 0)+(if clean v then 1 else 0)+(if clean v ∧ v%2=0 then 1 else 0) := by
    simp_rw [bad_iff]
    rw [show (3*v)/3=v by omega,show (3*v+1)/3=v by omega,show (3*v+2)/3=v by omega]
    have a : (3*v)%6≠5 := by omega
    have b : (3*v+1)%6≠5 := by omega
    have c : (3*v+2)%6≠5 ↔ v%2=0 := by omega
    simp [a,b,c,and_comm]
  simp_rw [terms]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  change allCount k+allCount k+evenCount k=Nat.fib (k+4)
  rw [(counts k).1,(counts k).2,@Nat.fib_add_two (k+2),@Nat.fib_add_two (k+1)]
  change Nat.fib (k+2)+Nat.fib (k+2)+Nat.fib (k+1)=Nat.fib (k+2)+(Nat.fib (k+1)+Nat.fib (k+2))
  omega

def misses (X : ℕ) := ((Finset.range X).filter (fun m => ¬crosses m)).card

theorem fib_bound (k : ℕ) : Nat.fib (2*k+4)≤3^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have f := @Nat.fib_add_two (2*k+4)
    have f' := @Nat.fib_add_two (2*k+3)
    have inc := @Nat.fib_le_fib_succ (2*k+3)
    change Nat.fib (2*k+4+1)=Nat.fib (2*k+3)+Nat.fib (2*k+4) at f'
    change Nat.fib (2*k+3)≤Nat.fib (2*k+4) at inc
    change Nat.fib (2*k+4+2) ≤ 3^(k+1)*3
    omega

theorem power_bound (k : ℕ) : (k+3)*3^k ≤ 3*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (k*3^k)]

theorem log_bound {X : ℕ} (hx : 0<X) : (Nat.log 4 X+3)*misses X≤27*X := by
  let k := Nat.log 4 X
  let cut := 3*2^(2*(k+1))
  have eq : 2^(2*(k+1))=4^(k+1) := by rw [pow_mul]; rfl
  have hi : X≤cut := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<4) X
    change X<4^(k+1) at this
    dsimp [cut]; rw [eq]; omega
  have sub : ((Finset.range X).filter (fun m => ¬crosses m)) ⊆
      ((Finset.range cut).filter (fun m => ¬crosses m)) := by
    intro m hm
    obtain ⟨inside,bad⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp inside).trans_le hi),bad⟩
  have comparison : misses X≤Nat.fib (2*(k+1)+4) :=
    (Finset.card_le_card sub).trans_eq (missing_count (2*(k+1)))
  have bound := comparison.trans (fib_bound (k+1))
  have use := Nat.mul_le_mul_left (k+3) bound
  have clearance := power_bound k
  have floor : 4^k≤X := Nat.pow_log_le_self _ hx.ne'
  rw [pow_succ,pow_succ] at use
  change (k+3)*misses X≤27*X
  nlinarith only [use,clearance,floor]

/-- The fraction of multipliers that fail the crossing test tends to zero. -/
theorem density_zero : Filter.Tendsto (fun X : ℕ => (misses X:ℝ)/X) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨K,hK⟩ := exists_nat_gt (27/ε)
  refine ⟨4^K,fun X hX => ?_⟩
  have positive : 0<X := lt_of_lt_of_le (pow_pos (by decide : 0<4) K) hX
  have Xpos : (0:ℝ)<X := by exact_mod_cast positive
  have kfloor : K≤Nat.log 4 X := Nat.le_log_of_pow_le (by decide) hX
  have gain := (div_lt_iff₀ pos).mp hK
  have cost : ((Nat.log 4 X:ℝ)+3)*(misses X:ℝ)≤27*(X:ℝ) := by exact_mod_cast log_bound positive
  have ratio : (misses X:ℝ)/X < ε := by
    apply (div_lt_iff₀ Xpos).mpr
    have kr : (K:ℝ) ≤ Nat.log 4 X := by exact_mod_cast kfloor
    have mul := mul_le_mul_of_nonneg_right kr pos.le
    have expanded := mul_lt_mul_of_pos_right (show (27:ℝ)<((Nat.log 4 X:ℝ)+3)*ε by linarith) Xpos
    by_contra! no
    have contrary := mul_le_mul_of_nonneg_left no (show (0:ℝ)≤(Nat.log 4 X:ℝ)+3 by positivity)
    nlinarith only [expanded,contrary,cost]
  simpa [Real.dist_eq,abs_of_nonneg (show 0≤(misses X:ℝ)/X by positivity)] using ratio

theorem useful_count (k : ℕ) :
    ((Finset.range (3*2^k)).filter crosses).card=3*2^k-Nat.fib (k+4) := by
  classical
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range (3*2^k)) crosses
  rw [missing_count,Finset.card_range] at total
  omega

theorem twenty_bit_scale :
    ((Finset.range 3145728).filter crosses).card = 3099360 := by
  have eq := useful_count 20
  exact eq.trans (by decide)

end
end NormalNumbers.SqrtTwoRoutes.MultiplierCount
