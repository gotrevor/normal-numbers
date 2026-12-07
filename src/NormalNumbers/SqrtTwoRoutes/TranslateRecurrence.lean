/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TranslateRecurrenceData

/-!
# Recurrence from balanced translate streams

The certificates are in `TranslateRecurrenceData`.

* `z_digit`, `rot_digit`: the cell of `fine x n` reads the binary digit `n` of the stream
  `m x + j/15` (`m = 1, 3, 5` with `j = 0`; `m = 1, 3` with `j ∈ {1, 2, 4, 8}`), using that
  `2^n mod 15` cycles through `1, 2, 4, 8`.
* `late_escape`: if a certificate checks and at arbitrarily large `N` every selected stream has
  `215 |2 ones - N| ≤ 2N`, the orbit of `x` is not eventually trapped in the certificate's set:
  the potential telescopes against the strict linear margin.
* `member_of_translates`: if at arbitrarily large `N` all eleven selected streams have ones count
  within `N/215` of `N/2`, then one fixed member of the trio `x, 3x, 5x` has all eight binary
  triples recurrent.

This is the positive counterpart to the all-multiples obstruction (`HexSixNine.never_member`,
`HexSixNine.ones_tendsto`): plain multiples do not suffice, these eleven translate streams do.
Nothing about `√2`; the eleven frequencies are OPEN for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TranslateRecurrence

open TrioMaximalComponents

open NormalNumbers TriplePin OnesTransfer DepthOneKeys

noncomputable def fine (x : ℝ) (n : ℕ) := ⌊360 * Int.fract (2^n*x)⌋₊
theorem fine_bounds (x : ℝ) (n : ℕ) :
    (fine x n : ℝ) ≤ 360 * Int.fract (2 ^ n * x) ∧ 360 * Int.fract (2 ^ n * x) < fine x n + 1 ∧
      fine x n < 360 := by
  have h0 := Int.fract_nonneg (2 ^ n * x)
  have h1 := Int.fract_lt_one (2 ^ n * x)
  refine ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _, ?_⟩
  have := Nat.floor_le (show 0 ≤ 360 * Int.fract (2 ^ n * x) by positivity)
  have : (fine x n : ℝ) < 360 := by unfold fine; linarith
  exact_mod_cast this

theorem fine_succ (x : ℝ) (n : ℕ) :
    fine x (n + 1) = 2 * fine x n % 360 ∨ fine x (n + 1) = (2 * fine x n + 1) % 360 := by
  obtain ⟨a1, a2, a3⟩ := fine_bounds x n
  set y := Int.fract (2 ^ n * x)
  set c := fine x n
  have hy : Int.fract (2 ^ (n + 1) * x) = Int.fract (2 * y) := by
    rw [MenuCoverEleven.fract_two_mul_fract, show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring]
  have hc' : fine x (n + 1) = ⌊360 * Int.fract (2 * y)⌋₊ := by unfold fine; rw [hy]
  have hy0 := Int.fract_nonneg (2 ^ n * x)
  rcases lt_or_ge c 180 with h6 | h6
  · have hc6 : (c : ℝ) + 1 ≤ 180 := by exact_mod_cast h6
    have hfr : Int.fract (2 * y) = 2 * y := Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩
    rw [hc', hfr]
    have hlo : ((2 * c : ℕ) : ℝ) ≤ 360 * (2 * y) := by push_cast; linarith
    have hhi : 360 * (2 * y) < ((2 * c : ℕ) : ℝ) + 2 := by push_cast; linarith
    rcases lt_or_ge (360 * (2 * y)) (((2 * c : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [Nat.floor_eq_iff (by positivity)]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hlo, hm⟩
    · right
      rw [Nat.floor_eq_iff (by positivity), Nat.mod_eq_of_lt (by omega)]
      push_cast at hm hhi ⊢; constructor <;> linarith
  · have hc6 : (180 : ℝ) ≤ c := by exact_mod_cast h6
    have hc12 : (c : ℝ) < 360 := by exact_mod_cast a3
    have hy1 := Int.fract_lt_one (2 ^ n * x)
    have hfl : ⌊2 * y⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (2 * y) = 2 * y - 1 := by rw [Int.fract, hfl]; push_cast; ring
    rw [hc', hfr]
    have hlo : ((2 * c - 360 : ℕ) : ℝ) ≤ 360 * (2 * y - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hhi : 360 * (2 * y - 1) < ((2 * c - 360 : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hm1 : 2 * c % 360 = 2 * c - 360 := by omega
    have hm2 : (2 * c + 1) % 360 = 2 * c - 360 + 1 := by omega
    rcases lt_or_ge (360 * (2 * y - 1)) (((2 * c - 360 : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [hm1, Nat.floor_eq_iff (by linarith)]; exact ⟨hlo, hm⟩
    · right
      rw [hm2, Nat.floor_eq_iff (by linarith)]
      push_cast at hm hhi ⊢; constructor <;> linarith



theorem coarse (x : ℝ) (n : ℕ) : fine x n / 3 = cell x n := by
  obtain ⟨a,b,_⟩ := fine_bounds x n
  obtain ⟨h,k,_⟩ := cell_bounds x n
  have s : 3*cell x n ≤ fine x n := by
    by_contra! hh
    have z : ((fine x n : ℕ):ℝ)+1 ≤ 3*(cell x n:ℝ) := by exact_mod_cast hh
    linarith
  have t : fine x n < 3*(cell x n+1) := by
    by_contra! hh
    have z : 3*((cell x n:ℝ)+1) ≤ fine x n := by exact_mod_cast hh
    linarith
  omega

theorem two_floor (t : ℝ) : ⌊2*Int.fract t⌋ = ⌊2*t⌋ % 2 := by
  have e : 2*Int.fract t = 2*t-((2*⌊t⌋ : ℤ):ℝ) := by rw [Int.fract]; push_cast; ring
  have lo : 0 ≤ ⌊2*Int.fract t⌋ := Int.floor_nonneg.mpr (by positivity)
  have hi : ⌊2*Int.fract t⌋ < 2 := by
    rw [Int.floor_lt]; have := Int.fract_lt_one t; push_cast; linarith
  rw [e,Int.floor_sub_intCast] at lo hi ⊢
  omega

abbrev valid (m j : ℕ) := m = 1 ∨ m = 3 ∨ (m = 5 ∧ j = 0)
noncomputable def stream (m j : ℕ) (x : ℝ) := (m:ℝ)*x+(j:ℝ)/15
noncomputable def Z (m j : ℕ) (x : ℝ) (n : ℕ) : ℤ := 2*(dg (stream m j x) n : ℤ)-1
theorem z_digit {m j : ℕ} (hm : valid m j) (x : ℝ) (n : ℕ) :
    z m ((2^n)*j) (fine x n) = Z m j x n := by
  let v := fine x n
  let r : ℕ := 2^n*j
  let A := m*v+24*r
  let q := A/180
  obtain ⟨hl,hh,_⟩ := fine_bounds x n
  change (v:ℝ) ≤ _ at hl
  change _ < (v:ℝ)+1 at hh
  have hm0 : 0 < (m:ℝ) := by rcases hm with h|h|⟨h,-⟩ <;> subst m <;> norm_num
  have a : 180*q ≤ A := by dsimp [q]; omega
  have b : A+m ≤ 180*(q+1) := by
    rcases hm with h|h|⟨h,hj⟩ <;> subst m
    · dsimp [q,A]; omega
    · dsimp [q,A]; omega
    · subst j; simp [q,A,r]; omega
  have ar : 180*(q:ℝ) ≤ (m:ℝ)*v+24*r := by exact_mod_cast a
  have br : (m:ℝ)*v+24*r+m ≤ 180*((q:ℝ)+1) := by exact_mod_cast b
  let t := Int.fract ((2:ℝ)^n*x)
  have f : ⌊2*((m:ℝ)*t+(r:ℝ)/15)⌋ = (q:ℤ) := by
    apply Int.floor_eq_iff.mpr
    change (v:ℝ) ≤ 360*t at hl
    change 360*t < (v:ℝ)+1 at hh
    push_cast
    constructor <;> linarith only [ar, br, mul_le_mul_of_nonneg_left hl hm0.le,
      mul_lt_mul_of_pos_left hh hm0]
  have rr : (r:ℝ) = (2:ℝ)^n*j := by simp [r]
  have e : 2*((2:ℝ)^n*stream m j x) = 2*((m:ℝ)*t+(r:ℝ)/15) +
      ((2*(m:ℤ)*⌊(2:ℝ)^n*x⌋ : ℤ):ℝ) := by
    simp only [t,Int.fract,stream,rr]
    push_cast; ring
  have digit := PairSqrtCount.dg_eq_floor (stream m j x) n
  rw [two_floor,e,Int.floor_add_intCast,f] at digit
  have hz : ((A%360)/180 : ℕ) = q%2 := by dsimp [q]; omega
  change 2*(((A%360)/180:ℕ):ℤ)-1 = 2*(dg (stream m j x) n : ℤ)-1
  rw [hz,digit,Int.natCast_mod]
  rw [show 2*(m:ℤ)*⌊(2:ℝ)^n*x⌋ = ((m:ℤ)*⌊(2:ℝ)^n*x⌋)*2 by ring]
  simp

theorem z_mod (m k v : ℕ) : z m k v = z m (k%15) v := by
  have h : (m*v+24*k)%360=(m*v+24*(k%15))%360 := by omega
  simp only [z,h]

theorem phase (n : ℕ) : 2^n%15=1 ∨ 2^n%15=2 ∨ 2^n%15=4 ∨ 2^n%15=8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

theorem rot_digit {m : ℕ} (hm : m=1 ∨ m=3) (x : ℝ) (n : ℕ) :
    rot m (fine x n) = Z m 1 x n+ Z m 2 x n+ Z m 4 x n+ Z m 8 x n := by
  have g (j : ℕ) : Z m j x n = z m ((2^n%15*(j%15))%15) (fine x n) := by
    rw [← z_digit (show valid m j from hm.elim Or.inl (fun h => Or.inr (Or.inl h)))]
    exact (z_mod m (2^n*j) _).trans (by rw [Nat.mul_mod (2^n) j 15])
  simp only [rot,g]
  rcases phase n with h|h|h|h <;> rw [h] <;> norm_num <;> ring

open UniversalEscapeWord

noncomputable def pre (m j : ℕ) (x : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, Z m j x n
noncomputable def rotatedPre (m : ℕ) (x : ℝ) (N : ℕ) :=
  pre m 1 x N+pre m 2 x N+pre m 4 x N+pre m 8 x N

abbrev selected (m j : ℕ) := ((m=1 ∨ m=3 ∨ m=5) ∧ j=0) ∨
    ((m=1 ∨ m=3) ∧ j ∈ [1,2,4,8])

theorem decompose (q : C) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, score q (fine x n) =
    q.a*pre 1 0 x N+q.b*pre 3 0 x N+q.c*pre 5 0 x N+
      q.e*rotatedPre 1 x N+q.f*rotatedPre 3 x N := by
  have h (m : ℕ) (hm : valid m 0) (n : ℕ) :
      z m 0 (fine x n) = Z m 0 x n := by simpa using z_digit hm x n
  simp only [score, h 1 (by decide),h 3 (by decide),h 5 (by decide),
    rot_digit (m:=1) (by decide),rot_digit (m:=3) (by decide),Finset.sum_add_distrib,
    ← Finset.mul_sum, rotatedPre, pre]

private theorem bounded (w s b : ℤ) (h : denom*|s| ≤ b) : denom*(w*s) ≤ |w| * b := by
  calc
    _ ≤ denom*|w*s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (denom*|s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem upper (q : C) (x : ℝ) (N : ℕ)
    (hf : ∀ m j, selected m j → denom*|pre m j x N| ≤ 2*N) :
    denom*(∑ n ∈ Finset.range N, score q (fine x n)) ≤ cost q*N := by
  have both (a b : ℤ) : denom*|a+b| ≤ denom*|a|+denom*|b| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)
  have rotB (m : ℕ) (hm : m=1 ∨ m=3) : denom*|rotatedPre m x N| ≤ 8*N := by
    have h (j : ℕ) (hj : j ∈ [1,2,4,8]) := hf m j (Or.inr ⟨hm,hj⟩)
    let P := fun j => pre m j x N
    change denom*|P 1+P 2+P 4+P 8| ≤ _
    linarith only [both (P 1) (P 2), both (P 1+P 2) (P 4), both (P 1+P 2+P 4) (P 8),
      h 1 (by decide),h 2 (by decide),h 4 (by decide),h 8 (by decide)]
  rw [decompose,cost]
  linarith only [bounded q.a _ _ (hf 1 0 (by decide)),bounded q.b _ _ (hf 3 0 (by decide)),
    bounded q.c _ _ (hf 5 0 (by decide)),bounded q.e _ _ (rotB 1 (by decide)),
    bounded q.f _ _ (rotB 3 (by decide))]

theorem late_escape {q : C} (hq : check q = true) {x : ℝ}
    (freq : ∀ L, ∃ N ≥ L, ∀ m j, selected m j → denom*|pre m j x N| ≤ 2*N) :
    Escapes q.mask x := by
  by_contra hx
  obtain ⟨M,ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  have ha (n : ℕ) (hn : M ≤ n) : active q (fine x n) = true := by
    simpa only [active,coarse] using ht n hn
  have edge (n : ℕ) (hn : M ≤ n) :
      height q (fine x (n+1)) - height q (fine x n) ≤ denom*score q (fine x n) - (cost q+1) := by
    have one := (List.all_eq_true.mp hq) (fine x n) (List.mem_range.mpr (fine_bounds x n).2.2)
    simp only [ha n hn,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at one
    have mem : fine x (n+1) ∈ [2*fine x n%360,(2*fine x n+1)%360] := by
      simpa using fine_succ x n
    simpa only [ha (n+1) (by omega),Bool.not_true,Bool.false_or,decide_eq_true_eq] using one.2 _ mem
  let F (N : ℕ) := denom*(∑ n ∈ Finset.range N, score q (fine x n)) -
    (cost q+1)*N - height q (fine x N)
  have mono (N : ℕ) (hn : M ≤ N) : F M ≤ F N := by
    induction N,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := edge n hn
      apply le_trans ih
      dsimp only [F]
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith
  obtain ⟨N,hN,bal⟩ := freq (M+(F M).natAbs+1)
  have h1 := mono N (by omega)
  have h2 := upper q x N bal
  have h3 : 0 ≤ height q (fine x N) := by unfold height; positivity
  have H : (F M) ≤ -(N:ℤ) := by
    calc
      _ ≤ F N := h1
      _ ≤ _ := by dsimp only [F]; linarith
  have habs : -(↑(F M).natAbs : ℤ) ≤ F M := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  omega

theorem pre_count (m j : ℕ) (x : ℝ) (N : ℕ) :
    pre m j x N = 2*(onesCount (stream m j x) N : ℤ)-N := by
  simp only [pre,Z,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,WindowDeficit.onesCount_eq_sum]
  push_cast; rfl

theorem result_of_supply
    (supply : ∀ p ∈ maxima, ∃ q, q.mask=p.2 ∧ check q=true)
    {x : ℝ} (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ m j, selected m j →
      |(onesCount (stream m j x) N : ℝ) - N/2| ≤ N/215) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3*x) t) ∨ ∀ t < 8, Rec3 (5*x) t := by
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q,h,hq⟩ := supply p hp
  rw [← h]
  apply late_escape hq
  intro L
  obtain ⟨N,hn,hf⟩ := freq L
  refine ⟨N,hn,fun m j hj => ?_⟩
  have b := abs_le.mp (hf m j hj)
  rw [pre_count,denom]
  have br : (215:ℝ)*|2*(onesCount (stream m j x) N:ℝ)-N| ≤ 2*N := by
    rw [show (215:ℝ)*|2*(onesCount (stream m j x) N:ℝ)-N| =
      |215*(2*(onesCount (stream m j x) N:ℝ)-N)| by rw [abs_mul];norm_num, abs_le]
    constructor <;> linarith [b.1,b.2]
  exact_mod_cast br

theorem member_of_translates {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ m j, selected m j →
      |(onesCount (stream m j x) N : ℝ)-N/2| ≤ N/215) :
    (∀ t<8, Rec3 x t) ∨ (∀ t<8, Rec3 (3*x) t) ∨ ∀ t<8, Rec3 (5*x) t := by
  apply result_of_supply _ freq
  intro p hp
  obtain ⟨q,hq,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage p hp)
  exact ⟨q,beq_iff_eq.mp eq,all_checked q hq⟩

end NormalNumbers.SqrtTwoRoutes.TranslateRecurrence
