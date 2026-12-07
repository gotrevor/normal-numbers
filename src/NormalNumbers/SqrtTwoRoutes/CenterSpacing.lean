/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SwitchBlock

/-!
# Centers of missed sharp pair windows: at most two per dyadic octave

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

The center of a missed window
`[N, 2N + 2)` is the unique set bit `m = 2u - e` (one-based) of `3x` in `(u, 2u]`, `u = N + 1`
(`failure_center`, from `SwitchBlock.failed_witness`).  Any three distinct centers `a < b < c`
have `2a < c` (`three_centers`: the middle window contains `b` alone), so a dyadic octave holds
at most two (`octave_card`) and there are at most `2k` centers up to `2^k`
(`count_through_pow`).  Unconditional, no literature input.  Weight: a logarithmic count of
distinct centers (disjoint missed windows); no last exceptional height and no count of starts.
-/

namespace NormalNumbers.SqrtTwoRoutes.CenterSpacing
open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin MultiImageRigidity SwitchBlock

/-- Positions m are one-based. The digit at m is indexed by m-1 in dg. -/
def Center (x : ℝ) (m : ℕ) : Prop :=
  ∃ N, (∀ k, N ≤ k → k < 2*N+2 →
    ¬ (OccursAt 2 x [1,1] k ∨ OccursAt 2 (3*x) [1,1] k)) ∧
    N+1 < m ∧ m ≤ 2*N+2 ∧ dg (3*x) (m-1) = 1

private theorem witness_bit (y : ℝ) (u e : ℕ) (b : ℤ) (he : e < u)
    (h : ⌊y*2^(2*u)⌋ = 2^u*(3*b)+2^e) :
    dg y (2*u-e-1) = 1 := by
  let m := 2*u-e
  have hu : (2:ℤ)^u = 2^e*2^(u-e) := by rw [← pow_add]; congr 1; omega
  have hm : m+e=2*u := by dsimp [m]; omega
  have hQ : ⌊y*2^(2*u)⌋ = (2:ℤ)^e * (2^(u-e)*(3*b)+1) := by rw [h,hu]; ring
  have hscale : y*2^(2*u)/(↑(2^e:ℕ):ℝ) = y*2^m := by
    rw [← hm,pow_add]; push_cast; field_simp
  have hf := Int.floor_div_natCast (y*2^(2*u)) (2^e)
  rw [hscale,hQ] at hf
  push_cast at hf
  rw [Int.mul_ediv_cancel_left _ (by positivity)] at hf
  have hd := dg_eq y (m-1)
  unfold Adder.rdigit at hd
  rw [show m-1+1=m by dsimp [m]; omega,hf] at hd
  have hk : u-e = (u-e-1)+1 := by omega
  rw [hk,pow_succ] at hd
  have oddfac : (2:ℤ)^(u-e-1)*2*(3*b) = 2*(2^(u-e-1)*(3*b)) := by ring
  rw [oddfac] at hd
  have small := dg_le y (m-1)
  change dg y (m-1) = 1
  omega

/-- Every failed sharp window after N=1 has a center, with the very
same exponent as its Diophantine witness. -/
theorem failure_center {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ k, N ≤ k → k < 2*N+2 → ¬pairAt k) :
    ∃ e < N+1, ∃ b : ℤ, b^2 + offset e = 2*((2:ℤ)^(N+1))^2 ∧
      Center (Real.sqrt 2) (2*(N+1)-e) := by
  obtain ⟨e,he,b,eq,hf⟩ := failed_witness hN h
  exact ⟨e,he,b,eq,N,h,by omega,by omega,witness_bit _ _ _ b he hf⟩

/-- Three ordered centers of any one real span more than a factor of two. -/
theorem three_centers {x : ℝ} {a b c : ℕ} (A : Center x a) (B : Center x b)
    (C : Center x c) (hab : a < b) (hbc : b < c) : 2*a < c := by
  obtain ⟨_,_,a0,_,ad⟩ := A
  obtain ⟨N,avoid,b0,b1,bd⟩ := B
  obtain ⟨_,_,c0,_,cd⟩ := C
  have before : a ≤ N+1 := by
    by_contra! hh
    have hz := single_spike (by omega : N < a-1) ad avoid (b-1) (by omega) (by omega)
    omega
  have after : 2*N+2 < c := by
    by_contra! hh
    have hz := single_spike (by omega : N < b-1) bd avoid (c-1) (by omega) (by omega)
    omega
  omega

/-- At most two different centers lie in any closed interval [r,2r]. -/
theorem octave_card (x : ℝ) (r : ℕ) (s : Finset ℕ)
    (h : ∀ m ∈ s, Center x m ∧ r ≤ m ∧ m ≤ 2*r) : s.card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,A,B,C,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp bad
  have rule (i j k : ℕ) (I : i ∈ s) (J : j ∈ s) (K : k ∈ s) :
      ¬ (i < j ∧ j < k) := by
    rintro ⟨ij,jk⟩
    have hz := three_centers (h i I).1 (h j J).1 (h k K).1 ij jk
    have hlo := (h i I).2.1
    have hhi := (h k K).2.2
    omega
  have := rule _ _ _ A B C
  have := rule _ _ _ A C B
  have := rule _ _ _ B A C
  have := rule _ _ _ B C A
  have := rule _ _ _ C A B
  have := rule _ _ _ C B A
  omega

/-- Up to height 2^k, the number of distinct centers is at most 2k. -/
theorem count_through_pow (x : ℝ) (k : ℕ) (s : Finset ℕ)
    (h : ∀ m ∈ s, Center x m ∧ m ≤ 2^k) : s.card ≤ 2*k := by
  induction k generalizing s with
  | zero =>
    suffices s = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨⟨N,_,hn,_,_⟩,hi⟩ := h m hm
    simp at hi
    omega
  | succ k ih =>
    let p := fun m : ℕ => m ≤ 2^k
    have lo := ih (s.filter p) (by
      intro m hm
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hm
      exact ⟨(h m hs).1,hr⟩)
    have hi := octave_card x (2^k) (s.filter fun m => ¬p m) (by
      intro m hm
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hm
      dsimp [p] at hr
      obtain ⟨cc,bound⟩ := h m hs
      rw [pow_succ] at bound
      exact ⟨cc,by omega,by omega⟩)
    have eq := Finset.card_filter_add_card_filter_not (s := s) p
    omega

end NormalNumbers.SqrtTwoRoutes.CenterSpacing
