/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SharpFifteen
import NormalNumbers.SqrtTwoRoutes.PairChainTwo

/-!
# The pair exception set has upper density at most `1/16` (every prefix) and `1/17` (limit)

Read `SharpFifteen.lean`, `PairChainTwo.lean` and `SharpPair.lean` (`all_sharp_iff`).

A start `n` is good (`good X`, `mem_good`) when `11` occurs in `√2 − 1` or `3(√2 − 1)` at some start
in `[n, 2n + 2)`; otherwise `Miss n`.

* **`cluster`**: two exceptional starts `a ≤ b ≤ 2a + 2` have exceptional union, and
  `SharpFifteen.top` forces `30(b − a) + 15 ≤ a`; every start between them is exceptional, so each
  doubling band holds at most one short interval of exceptions.
* `fifteen`, `sixteen`: the counting bounds per dyadic band.
* **`every_prefix`**: `15 X ≤ 16 · |good X|` for EVERY `X`, unconditionally.  The `448` verified
  initial starts (`PairChainTwo.base`) pay the `224`-unit induction reserve up to `X < 2^28`.
* **`lower_density`**: for every `ε > 0`, eventually `(16/17 − ε) X ≤ |good X|`.

**Weight.**  A density statement for the pair window `[n, 2n + 2)`: at least `15/16` of starts in
every prefix, and asymptotically `16/17`.  No density for either stream alone, and not the open
statement that every start is good.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairExceptionDensity
open NormalNumbers SharpPair PairPadeWindow

/-- The digits are fractional; the integer translates in pairHit do not affect them. -/
def Free (a e : ℕ) : Prop := ∀ i, a ≤ i → i < e → ¬pairHit i
def Miss (a : ℕ) : Prop := Free a (2*a+2)

private theorem glue {a b e z : ℕ} (left : Free a e) (right : Free b z)
    (touch : b ≤ e) : Free a z := by
  intro i hi he
  by_cases h : i < e
  · exact left i hi h
  · exact right i (by omega) he

private theorem p15 {a b : ℕ} (free : Free a (2*b+2)) : 30*b+15 ≤ 31*a := by
  obtain ⟨i,ha,hi,hit⟩ := SharpFifteen.top a
  have : ¬i<2*b+2 := fun h => free i ha h hit
  omega

private theorem p16 {a b : ℕ} (free : Free a (2*b+2)) : 32*b+48 ≤ 33*a+416687 := by
  obtain ⟨i,ha,hi,hit⟩ := pairWindowBound_sixteenth a
  have : ¬i<2*b+2 := fun h => free i ha h hit
  omega

/-- Two exceptional starts in a common doubling band force the complete interval
between them to be exceptional, with an explicit bound on its length. -/
theorem cluster {a b : ℕ} (ha : Miss a) (hb : Miss b) (hab : a ≤ b) (touch : b ≤ 2*a+2) :
    30*(b-a)+15 ≤ a ∧ ∀ n, a ≤ n → n ≤ b → Miss n := by
  have free : Free a (2*b+2) := glue ha hb touch
  have := p15 free
  exact ⟨by omega,fun n hn hn' i h1 h2 => free i (by omega) (by omega)⟩

private theorem count {W E : ℕ} (reserve : ℕ)
    (cost : ∀ a b : ℕ, a ≤ b → Free a (2*b+2) → W*(b-a+1)+a/2 ≤ b+E)
    (k : ℕ) : ∀ X < 2^k, ∀ T : Finset ℕ, (∀ n ∈ T, n ≤ X ∧ Miss n) →
    (∀ n ∈ T, 2*reserve ≤ n) → W*T.card + min reserve X ≤ X+E*k := by
  classical
  induction k with
  | zero =>
    intro X hX T h gate
    have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro n hn
      have ⟨le,miss⟩ := h n hn
      have := p15 (a:=n) (b:=n) miss
      simp at hX
      omega)
    simp [empty]
  | succ k ih =>
    intro X hX T h gate
    by_cases ne : T.Nonempty
    · let b := T.max' ne
      have bT : b ∈ T := Finset.max'_mem _ _
      have ⟨bX,bmiss⟩ := h b bT
      let late := T.filter fun n => b ≤ 2*n+2
      let early := T.filter fun n => ¬ b ≤ 2*n+2
      have bLate : b ∈ late := Finset.mem_filter.mpr ⟨bT,by omega⟩
      have hLate : late.Nonempty := ⟨b,bLate⟩
      let a := late.min' hLate
      have aLate : a ∈ late := Finset.min'_mem _ _
      obtain ⟨aT,touch⟩ := Finset.mem_filter.mp aLate
      have ab : a ≤ b := Finset.le_max' _ _ aT
      have free : Free a (2*b+2) := glue (h a aT).2 bmiss touch
      have span := cost a b ab free
      have lateSub : late ⊆ Finset.Icc a b := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Finset.min'_le _ _ hn,Finset.le_max' _ _ (Finset.mem_filter.mp hn).1⟩
      have lateSize : late.card ≤ b-a+1 := by
        have hh := Finset.card_le_card lateSub
        rw [Nat.card_Icc] at hh
        omega
      have earlyObs : ∀ n ∈ early, n ≤ a/2 ∧ Miss n := by
        intro n hn
        obtain ⟨nt,beyond⟩ := Finset.mem_filter.mp hn
        have miss := (h n nt).2
        refine ⟨?_,miss⟩
        by_contra! hn'
        have both := glue miss free (show a ≤ 2*n+2 by omega)
        have := p15 both
        omega
      have xhalf : a/2 < 2^k := by rw [pow_succ] at hX; omega
      have credit : reserve ≤ a/2 := by have := gate a aT; omega
      have ec := ih (a/2) xhalf early earlyObs (fun n hn => gate n (Finset.mem_filter.mp hn).1)
      rw [Nat.min_eq_left credit] at ec
      rw [Nat.min_eq_left (show reserve ≤ X by omega)]
      have lc := Nat.mul_le_mul_left W lateSize
      have split : late.card+early.card=T.card := Finset.card_filter_add_card_filter_not _
      rw [←split,Nat.mul_add,Nat.mul_succ]
      omega
    · have slack := min_le_right reserve X
      simp only [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty, Nat.mul_zero,
        Nat.zero_add]
      omega

/-- A small additive error per binary digit of the cutoff, with a sharp-intercept pair bound. -/
theorem fifteen (k X : ℕ) (hx : X<2^k) (T : Finset ℕ)
    (h : ∀ n ∈ T, n ≤ X ∧ Miss n) : 16*T.card ≤ X+8*k := by
  simpa using count (W:=16) (E:=8) 0 (fun a b ab free => by have := p15 free; omega) k X hx T h
    (by simp)

/-- The asymptotically stronger coefficient from the 33/16 pair theorem. -/
theorem sixteen (k X : ℕ) (hx : X<2^k) (T : Finset ℕ)
    (h : ∀ n ∈ T, n ≤ X ∧ Miss n) : 17*T.card ≤ X+208337*k := by
  simpa using count (W:=17) (E:=208337) 0 (fun a b ab free => by have := p16 free; omega) k X hx T
    h (by simp)

noncomputable def good (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun n => ¬ Miss n

theorem mem_good {n X : ℕ} : n ∈ good X ↔ n < X ∧
    ∃ i, n ≤ i ∧ i < 2*n+2 ∧ pairHit i := by
  classical
  unfold good
  rw [Finset.mem_filter,Finset.mem_range]
  unfold Miss Free
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_contra none
    exact h (fun i il ir hit => none ⟨i,il,ir,hit⟩)
  · rintro ⟨i,il,ir,hit⟩ free
    exact free i il ir hit

private theorem square_le (q : ℕ) (hq : 6 ≤ q) : q*q ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    have t := Nat.mul_le_mul_left q (show 3 ≤ q by omega)
    nlinarith only [ih,hq,t]

/-- For every positive epsilon the hit windows eventually have proportion
at least 16/17 minus epsilon among all starts below X. -/
theorem lower_density {ε : ℝ} (he : 0 < ε) : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (16/17 - ε)*(X:ℝ) ≤ (good X).card := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  have rL : 0 < (L:ℝ) := lt_trans (one_div_pos.mpr he) hL
  have large : 1 < ε*L := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hL
  let Q := 6+2*(208337*L)
  refine ⟨2^Q,fun X above => ?_⟩
  have Xpos : 0 < X := lt_of_lt_of_le (Nat.two_pow_pos _) above
  let q := Nat.log 2 X
  have qlo : Q ≤ q := Nat.le_log_of_pow_le (by decide) above
  have sq := square_le q (show 6 ≤ q by dsimp [Q] at qlo; omega)
  have big : 2^q ≤ X := Nat.pow_log_le_self _ Xpos.ne'
  have cost : (208337*L)*(q+1) ≤ X := by
    have small : 2*(208337*L) ≤ q := by dsimp [Q] at qlo; omega
    have p := Nat.mul_le_mul_right q small
    have p' := Nat.mul_le_mul_left (208337*L) (show 1≤q by dsimp [Q] at qlo; omega)
    nlinarith only [p,p',sq,big]
  let T := (Finset.range X).filter Miss
  have cnt := sixteen (q+1) X (Nat.lt_pow_succ_log_self (by decide) X) T (by
    intro n hn
    obtain ⟨inside,miss⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_range.mp inside).le,miss⟩)
  have part : T.card + (good X).card = X := by
    simpa [T,good] using Finset.card_filter_add_card_filter_not (s:=Finset.range X) Miss
  have total : 16*L*X ≤ 17*L*(good X).card+X := by
    have cc := Nat.mul_le_mul_left L cnt
    have eq := congrArg (fun n => 17*L*n) part
    nlinarith only [cc,eq,cost]
  have realTotal : (16:ℝ)*L*X ≤ 17*L*(good X).card+X := by exact_mod_cast total
  apply le_of_mul_le_mul_left (a:=17*(L:ℝ)) _ (by positivity)
  have gain := mul_le_mul_of_nonneg_right large.le (show 0 ≤ (X:ℝ) by positivity)
  have term : 0 ≤ ε*L*X := by positivity
  nlinarith only [realTotal,gain,term]

private theorem large_budget (q : ℕ) (hq : 28 ≤ q) : 16*208337*(q+1) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- At every cutoff, at least fifteen sixteenths of starts have a pair hit in their
own window.  The reserve of 224 is supplied by the initial 448 good starts. -/
theorem every_prefix (X : ℕ) : 15*X ≤ 16*(good X).card := by
  classical
  let T := (Finset.range X).filter Miss
  have obs : ∀ n ∈ T, n ≤ X ∧ Miss n := by
    intro n hn
    obtain ⟨inside,miss⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_range.mp inside).le,miss⟩
  have gate : ∀ n ∈ T, 2*224 ≤ n := by
    intro n hn
    by_contra! small
    obtain ⟨i,l,r,hit⟩ := PairChainTwo.base n (by omega)
    exact (obs n hn).2 i l r hit
  have part : T.card + (good X).card = X := by
    simpa [T,good] using Finset.card_filter_add_card_filter_not (s:=Finset.range X) Miss
  suffices 16*T.card ≤ X by omega
  by_cases small : X < 2^28
  · by_cases lo : 224 ≤ X
    · have cnt := count (W:=16) (E:=8) 224 (fun a b ab free => by have := p15 free; omega)
          28 X small T obs gate
      rw [Nat.min_eq_left lo] at cnt
      omega
    · have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro n hn
        have := gate n hn
        have := (obs n hn).1
        omega)
      simp [empty]
  · let q := Nat.log 2 X
    have pos : X ≠ 0 := by omega
    have hq : 28 ≤ q := Nat.le_log_of_pow_le (by decide) (Nat.le_of_not_gt small)
    have bound := (large_budget q hq).trans (Nat.pow_log_le_self 2 pos)
    have cnt := sixteen (q+1) X (Nat.lt_pow_succ_log_self (by decide) X) T obs
    omega

end NormalNumbers.SqrtTwoRoutes.PairExceptionDensity
