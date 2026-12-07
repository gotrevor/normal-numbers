/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CubicJunction
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# Height classification of every finite menu

Read `HeightMenu.lean` and `CubicJunction.lean`.  Uniform windows use `HeightMenu.Uniform`.

`menuHit S x i`: some `m ∈ S` has `11` at `i` in `m x`.

* `pair_menu_upper`, `crossing_upper`: for `1, 3 ∈ S`, the pair window holds at slope `4` with
  coefficient `3`.  A crossing member `m ∈ S` gives slope `2` with coefficient `1`, and an additive
  constant depending on `m`.
* `lower_one`, `lower_three`: no `β < 1` works for any finite `S`, and no `β < 3` works when no
  member crosses (the `CubicJunction` obstructions at `N = 0`).
* **`classify`**: for finite `S ∋ 1, 3` and real `β`, some `α, γ` give
  `Uniform (menuHit S) α β γ` iff `3 ≤ β`, or `1 ≤ β` and some `m ∈ S` crosses.
* **`coefficient_one_iff`**, `signals_iff`, `examples`: coefficient `1` is attainable iff some
  member passes the executable test `signals`; `5` and `9` pass and `7` does not.
* **`slope_plus_height`**: `α + β ≥ 3` for EVERY finite `S`, even without `1` or `3`.  The proof
  adapts the delayed family to every `m ≤ 2^K` (`delayed_zero`).  So for a crossing menu with `1`
  and `3`, `α = 2` and `β = 1` are jointly optimal.

**Weight.**  Every finite multiplier menu is classified by its height cost.  Non-crossing members
cannot cooperate: one cubic input defeats them all at once.  Varying quadratics; `√2` is untouched.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiniteHeightMenu
open NormalNumbers TriplePin PairSqrtCount JunctionCriterion TrioEleven HeightMenu

/-- A start of 11 in at least one selected stream. -/
def menuHit (S : Finset ℕ) (x : ℝ) (i : ℕ) : Prop :=
  ∃ m ∈ S, dg ((m:ℝ)*x) i=1 ∧ dg ((m:ℝ)*x) (i+1)=1

theorem of_pair {S : Finset ℕ} (one : 1∈S) (three : 3∈S) {x : ℝ} {i : ℕ}
    (hit : Hit x i) : menuHit S x i := by
  rcases hit with hx|hx
  · exact ⟨1,one,by simpa using hx⟩
  · exact ⟨3,three,by simpa using hx⟩

theorem pair_menu_upper {S : Finset ℕ} (one : 1∈S) (three : 3∈S) :
    Uniform (menuHit S) 4 3 23 := by
  intro x a b c H hy ha eq hH aH bH cH N
  obtain ⟨i,lo,hi,hit⟩ := pair_upper x a b c H hy ha eq hH aH bH cH N
  exact ⟨i,lo,hi,of_pair one three hit⟩

theorem crossing_upper {S : Finset ℕ} (one : 1∈S) (three : 3∈S) {m : ℕ}
    (hm : m∈S) (cross : crosses m) : ∃ C : ℕ, Uniform (menuHit S) 2 1 C := by
  obtain ⟨h,test⟩ := cross
  let e := 2*(h+1)+(m+1)
  let C := 4+e
  refine ⟨C,?_⟩
  intro x a b c H hy ha eq hH aH bH cH N
  let L := Nat.log 2 H
  have hlog : (H:ℝ)<2^(L+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) H
  have run := HeightTrio.zeroRun_height hy ha eq (by exact_mod_cast hH) aH bH cH
  have v : 8*(H:ℝ)*2^e ≤ (2:ℝ)^(L+C) := by
    have de : L+C=(L+1)+3+e := by dsimp [C]; omega
    rw [de,pow_add (2:ℝ) (L+1+3) e,pow_add (2:ℝ) (L+1) 3]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
    linarith
  have w : (2:ℝ)^(h+m+2) ≤ 2^(L+C) :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [C,e]; omega)
  have vmax : max (8*(H:ℝ)*2^e) (2^(h+m+2)) ≤ (2:ℝ)^(L+C) := max_le v w
  obtain ⟨i,lo,hi,hit⟩ := trio_window_of (d:=2) (t:=m) (A:=8*H)
    test (Nat.lt_two_pow_self (n:=m)).le (by decide) run N (N+(L+C)) (by
      change max (8*(H:ℝ)*2^e) (2^(h+m+2)) * 2^(2*N) ≤ 2^(N+(N+(L+C)))
      rw [show N+(N+(L+C))=(L+C)+2*N by omega,pow_add (2:ℝ) (L+C) (2*N)]
      exact mul_le_mul_of_nonneg_right vmax (by positivity))
  refine ⟨i,lo,?_,?_⟩
  · change (i:ℝ) < 2*N+1*(L:ℝ)+C
    have sub : i < 2*N+L+C := by omega
    exact_mod_cast (by simpa only [one_mul] using sub : i < 2*N+1*L+C)
  · rcases hit with hp|win
    · exact of_pair one three hp
    · exact ⟨m,hm,win⟩

/-- Instantiate a uniform theorem at the monic cubic-shadow family, at N=0. -/
theorem root_test {P : ℝ → ℕ → Prop} {α β γ : ℝ} (all : Uniform P α β γ) (k : ℕ) :
    ∃ i : ℕ, (i:ℝ)<β*Nat.log 2 (CubicJunction.H k)+γ ∧ P (CubicJunction.root k) i := by
  obtain ⟨irr,eq,⟨one,bh,ch⟩,_⟩ := CubicJunction.height k
  let q := CubicJunction.q k
  let H := CubicJunction.H k
  obtain ⟨i,_,hi,hit⟩ := all (CubicJunction.root k) 1 (-(9*q:ℤ)) 9 H irr
    (by decide) (by push_cast; linarith) one (by norm_num; exact_mod_cast one)
    (by push_cast; rw [abs_neg,abs_of_nonneg (by positivity)]; exact_mod_cast bh)
    (by norm_num; exact_mod_cast ch) 0
  exact ⟨i,by simpa [H] using hi,hit⟩

theorem lower_one (S : Finset ℕ) {α β γ : ℝ} (hb : β<1) :
    ¬ Uniform (menuHit S) α β γ := by
  intro all
  obtain ⟨k,_,none⟩ := CubicJunction.all_obstruction (S.sup id) 0 (γ:=γ) hb
  obtain ⟨i,hi,m,hm,hit,_⟩ := root_test all k
  have bound : m ≤ S.sup id := Finset.le_sup (f:=id) hm
  have := none m bound i hi
  omega

theorem lower_three {S : Finset ℕ} (none : ¬∃ m ∈ S, crosses m) {α β γ : ℝ} (hb : β<3) :
    ¬ Uniform (menuHit S) α β γ := by
  intro all
  obtain ⟨k,_,avoid⟩ := CubicJunction.noncrossing_obstruction (S.sup id) 0 (γ:=γ) hb
  obtain ⟨i,hi,m,hm,hit⟩ := root_test all k
  have bound : m ≤ S.sup id := Finset.le_sup (f:=id) hm
  exact avoid m bound (fun yes => none ⟨m,hm,yes⟩) i hi hit

theorem increase {S : Finset ℕ} {α β β' γ : ℝ} (all : Uniform (menuHit S) α β γ) (le : β≤β') :
    Uniform (menuHit S) α β' γ := by
  intro x a b c H hy ha eq hH aH bH cH N
  obtain ⟨i,lo,hi,hit⟩ := all x a b c H hy ha eq hH aH bH cH N
  have := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H))
  exact ⟨i,lo,by linarith,hit⟩

/-- The set of attainable height coefficients for any finite menu containing
1 and 3. The slope and intercept may be any fixed reals. -/
theorem classify {S : Finset ℕ} (one : 1∈S) (three : 3∈S) (β : ℝ) :
    (∃ α γ : ℝ, Uniform (menuHit S) α β γ) ↔
      3≤β ∨ (1≤β ∧ ∃ m ∈ S, crosses m) := by
  constructor
  · rintro ⟨α,γ,all⟩
    by_cases high : 3≤β
    · exact Or.inl high
    right
    refine ⟨le_of_not_gt (fun low => lower_one S low all),?_⟩
    by_contra none
    exact lower_three none (lt_of_not_ge high) all
  · rintro (high|⟨low,m,hm,cross⟩)
    · exact ⟨4,23,increase (pair_menu_upper one three) high⟩
    · obtain ⟨C,all⟩ := crossing_upper one three hm cross
      exact ⟨2,C,increase all low⟩

/-- The delayed family allows arbitrary bounded multipliers by charging K bits
when the pool is contained in [0,2^K]. -/
theorem delayed_zero {N j m K : ℕ} (hN : 1≤N) (hj : N≤j) (hm : m≤2^K)
    (room : j+1+K≤3*N) : dg ((m:ℝ)*DelayedTrio.xd N 0) j=0 := by
  rw [DelayedTrio.xd_eq]; norm_num only [pow_zero]
  let t := DelayedTrio.tk N 1
  let T := t^2/((1:ℝ)*2^N)
  have nn : 0≤T := by dsimp [T]; positivity
  have gap : (1:ℝ)/2^N-t=T := DelayedTrio.tk_gap N (by norm_num)
  have lt : T*(2:ℝ)^(3*N)<1 := by
    have r := DelayedTrio.tk_pert N (k:=(1:ℝ)) (by norm_num)
    rw [one_mul,one_mul,lt_div_iff₀ (by positivity)] at r
    simpa [T,t] using r
  apply DelayedTrio.dg_zero_near (K:=m*((2:ℤ)^(j-1)-2^(j-N))) (e:=m*T)
  · change (m:ℝ)*(1/2-t)*2^j=_ 
    have split : 1/2-t=(1/2-(1:ℝ)/2^N)+T := by linarith
    have a := DelayedTrio.D_mul hN hj
    rw [split]; push_cast at *
    linear_combination (m:ℝ)*a
  · positivity
  · have size : m*2^(j+1)≤2^(3*N) := calc
      _ ≤ 2^K*2^(j+1) := Nat.mul_le_mul_right _ hm
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have realSize : (m:ℝ)*2^(j+1)≤2^(3*N) := by exact_mod_cast size
    have := mul_le_mul_of_nonneg_right realSize nn
    linarith

/-- No finite choice of multipliers can beat the tradeoff α+β≥3.
Each test uses a different irrational quadratic, with log-height N+5. -/
theorem slope_plus_height {S : Finset ℕ} {α β γ : ℝ} (all : Uniform (menuHit S) α β γ) :
    3 ≤ α+β := by
  by_contra! bad
  let K := S.sup id
  obtain ⟨n,hn⟩ := exists_nat_gt ((5*β+γ+K+1)/(3-(α+β)))
  let N := n+1
  have hN : 1≤N := by dsimp [N]; omega
  obtain ⟨aH,bH,cH⟩ := DelayedTrio.xd_height (s:=0) hN
  obtain ⟨i,lo,hi,m,ms,bit,_⟩ := all (DelayedTrio.xd N 0) _ _ _ (DelayedTrio.hgt N 0)
    (DelayedTrio.xd_irrational hN) (by norm_num) (DelayedTrio.xd_root N 0)
    Nat.one_le_two_pow aH bH cH N
  rw [DelayedTrio.log_hgt] at hi
  have gain := (div_lt_iff₀ (show 0<3-(α+β) by linarith)).mp hn
  have step : (n:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have inc := mul_le_mul_of_nonneg_right step (show 0≤3-(α+β) by linarith)
  push_cast at hi
  have endReal : (i:ℝ)+1+K≤3*(N:ℝ) := by linarith
  have endNat : i+1+K≤3*N := by exact_mod_cast endReal
  have mk : m≤K := Finset.le_sup (f:=id) ms
  have dig := delayed_zero hN lo (mk.trans (Nat.lt_two_pow_self (n:=K)).le) endNat
  omega

/-- Executable arithmetic test: the remainder is 5 modulo 6, or the quotient
by 3 contains adjacent ones. Testing bit positions below m always suffices. -/
def signals (m : ℕ) : Bool :=
  decide (m%6=5) || (List.range m).any (fun k => decide (3*2^k ≤ (m/3)%(4*2^k)))

theorem signals_iff (m : ℕ) : signals m = true ↔ crosses m := by
  rw [binary_test]
  simp only [signals,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  constructor
  · rintro (h|⟨k,_,yes⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k,yes⟩
  · rintro (h|⟨k,yes⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k,?_,yes⟩
      have := Nat.mod_le (m/3) (4*2^k)
      have := Nat.lt_two_pow_self (n:=k)
      omega

theorem coefficient_one_iff {S : Finset ℕ} (one : 1∈S) (three : 3∈S) :
    (∃ α γ : ℝ, Uniform (menuHit S) α 1 γ) ↔ ∃ m ∈ S, signals m = true := by
  rw [classify one three]
  simp_rw [signals_iff]
  norm_num

theorem examples : signals 5 = true ∧ signals 7 = false ∧ signals 9 = true := by decide

end NormalNumbers.SqrtTwoRoutes.FiniteHeightMenu
