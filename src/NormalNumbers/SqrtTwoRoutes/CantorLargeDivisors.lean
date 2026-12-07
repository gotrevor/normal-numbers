/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Cantor packing for the large primes

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`digits n` is the set of integers whose first `n` base-four
digits are `0` or `1`.  `divisible_packing`: if each retained `F ∈ digits (a + b)` lies in
`(y √2 - 1, y √2)` for a multiple `y` of one `p ≥ 4^a`, at most one lies in each base-four prefix
cell, so at most `2^b` survive.  `large_weight_le` re-indexes by subsets `T ⊆ range (a + b)`
(`fourSum T = Σ_{j ∈ T} 4^j`, `image_fourSum`, `fourSum_injOn`) and bounds the total weight
(`w ≤ 1`) of candidates with SOME divisor in a set `P` of integers `≥ 4^a` by `#P 2^b`,
counting each candidate once.  This is the large-prime input of the off-resonance sieve with
`b = L - a`.

**POSITIVE (kernel), elementary.**  Counting only.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorLargeDivisors

open Finset

/-- Integers with only zero and one among their first L base-four digits, padded on the left. -/
def digits : ℕ → Finset ℕ
  | 0 => {0}
  | L+1 => digits L ∪ (digits L).image (· + 4^L)

theorem digit_lt {n F : ℕ} (h : F ∈ digits n) : F < 4^n := by
  induction n generalizing F with
  | zero => simpa [digits] using h
  | succ n ih =>
    rcases mem_union.mp h with h|h
    · have := ih h; rw [pow_succ]; omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have := ih ha; rw [pow_succ]; omega

theorem card_digits (n : ℕ) : (digits n).card = 2^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have hd : Disjoint (digits n) ((digits n).image (· + 4^n)) := by
      refine disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb
      have := digit_lt ha; omega
    rw [digits,card_union_of_disjoint hd,card_image_of_injective _ (add_left_injective _),ih,
      pow_succ]
    omega

theorem mem_high_digits {a b F : ℕ} (h : F ∈ digits (a+b)) : F / 4^a ∈ digits b := by
  induction b generalizing F with
  | zero => simp [digits, Nat.div_eq_of_lt (by simpa using digit_lt h : F < 4^a)]
  | succ b ih =>
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (ih h)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      apply mem_union_right
      refine mem_image.mpr ⟨_,ih hz,?_⟩
      change z / 4^a + 4^b = (z+4^(a+b))/4^a
      rw [pow_add,Nat.add_mul_div_left _ _ (by positivity)]

theorem packing {a b : ℕ} (S : Finset ℕ) (hs : S ⊆ digits (a+b))
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u < v → u + 4^a ≤ v) : S.card ≤ 2^b := by
  rw [← card_digits b]
  apply card_le_card_of_injOn (· / 4^a) (fun _ h => mem_high_digits (hs h))
  intro u hu v hv he
  change u / 4^a = v / 4^a at he
  have no (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (hlt : u < v) (he : u / 4^a = v / 4^a) :
      False := by
    have hl := Nat.div_mul_le_self u (4^a)
    have hr := Nat.lt_mul_div_succ v (by positivity : 0 < 4^a)
    rw [← he,Nat.mul_add,Nat.mul_comm (4^a) (u/4^a)] at hr
    have := hsep u hu v hv hlt
    omega
  rcases lt_trichotomy u v with h|h|h
  · exact (no _ _ hu hv h he).elim
  · exact h
  · exact (no _ _ hv hu h he.symm).elim

/-- If each retained integer lies just below sqrt(2) times a multiple of p, at most one
lies in each occupied base-four prefix cell of width at most p. -/
theorem divisible_packing {a b p : ℕ} (hp : 4^a ≤ p)
    (S : Finset ℕ) (hs : S ⊆ digits (a+b))
    (hy : ∀ F ∈ S, ∃ y : ℕ, p ∣ y ∧ (F:ℝ) < y*Real.sqrt 2 ∧ y*Real.sqrt 2 < F+1) :
    S.card ≤ 2^b := by
  apply packing S hs
  intro u hu v hv huv
  obtain ⟨_,⟨i,rfl⟩,hli,hri⟩ := hy u hu
  obtain ⟨_,⟨j,rfl⟩,hlj,hrj⟩ := hy v hv
  have hr : (1:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs0 : (0:ℝ) ≤ Real.sqrt 2 := by positivity
  have hu1 : (u:ℝ)+1 ≤ v := by exact_mod_cast huv
  have hij : i < j := by
    by_contra! h
    have h' : ((p*j:ℕ):ℝ) ≤ (p*i:ℕ) := by exact_mod_cast Nat.mul_le_mul_left p h
    linarith [mul_le_mul_of_nonneg_right h' hs0]
  have hij' : p*i+p ≤ p*j := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left p (Nat.succ_le_of_lt hij)
  have h' : ((p*i:ℕ):ℝ) + p ≤ (p*j:ℕ) := by exact_mod_cast hij'
  have h'' := mul_le_mul_of_nonneg_right h' hs0
  rw [add_mul] at h''
  have hpl : (p:ℝ) ≤ p*Real.sqrt 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hr.le)]
  have huv' : (u:ℝ)+p < v+1 := by linarith only [hli,hrj,h'',hpl]
  have hnat : u+p < v+1 := by exact_mod_cast huv'
  omega

/-- Reindex the packing bound by subsets, the indices of the Fourier mean. -/
def fourSum (S : Finset ℕ) : ℕ := ∑ j ∈ S, 4^j

theorem image_fourSum (L : ℕ) : (range L).powerset.image fourSum = digits L := by
  induction L with
  | zero => simp [digits,fourSum]
  | succ L ih =>
    rw [range_add_one,powerset_insert,image_union,ih,digits,← ih,image_image,image_image]
    congr 1
    apply image_congr
    intro S hS
    have hn : L ∉ S := fun h => (Nat.lt_irrefl L) (mem_range.mp (mem_powerset.mp hS h))
    simp [fourSum,hn,add_comm]

theorem fourSum_injOn (L : ℕ) : Set.InjOn fourSum (↑(range L).powerset) := by
  rw [← card_image_iff,image_fourSum,card_digits,card_powerset,card_range]

theorem subset_divisible_packing {a b p : ℕ} (hp : 4^a ≤ p) (X : Finset (Finset ℕ))
    (hX : X ⊆ (range (a+b)).powerset)
    (hy : ∀ T ∈ X, ∃ y : ℕ, p ∣ y ∧ (fourSum T:ℝ) < y*Real.sqrt 2 ∧
      y*Real.sqrt 2 < fourSum T+1) : X.card ≤ 2^b := by
  have hi : Set.InjOn fourSum (↑X) := (fourSum_injOn _).mono hX
  rw [← card_image_of_injOn hi]
  apply divisible_packing hp
  · rw [← image_fourSum]
    exact image_mono fourSum hX
  · intro F hF
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hF
    exact hy T hT

/-- Total discarded weight over all large prime divisors. Candidates are counted
once even if several primes divide their associated integer. -/
theorem large_weight_le {a b : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, 4^a ≤ p)
    (X : Finset (Finset ℕ)) (hX : X ⊆ (range (a+b)).powerset)
    (w : Finset ℕ → ℝ) (y : Finset ℕ → ℕ) (hw : ∀ T ∈ X, w T ≤ 1)
    (hgap : ∀ T ∈ X, 0 < w T → (fourSum T:ℝ) < y T*Real.sqrt 2 ∧
      y T*Real.sqrt 2 < fourSum T+1) :
    ∑ T ∈ X.filter (fun T => 0 < w T ∧ ∃ p ∈ P, p ∣ y T), w T ≤ P.card * (2:ℝ)^b := by
  classical
  let B := fun p => X.filter fun T => 0 < w T ∧ p ∣ y T
  have hB : ∀ p ∈ P, (B p).card ≤ 2^b := by
    intro p h
    apply subset_divisible_packing (hp p h) _ ((filter_subset ..).trans hX)
    intro T hT
    obtain ⟨hm,hw',hd⟩ := mem_filter.mp hT
    exact ⟨y T,hd,hgap T hm hw'⟩
  have hh : X.filter (fun T => 0 < w T ∧ ∃ p ∈ P, p ∣ y T) ⊆ P.biUnion B := by
    intro T h
    obtain ⟨hx,hw',p,hp',hd⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hx,hw',hd⟩⟩
  calc
    _ ≤ ∑ T ∈ X.filter (fun T => 0 < w T ∧ ∃ p ∈ P, p ∣ y T), (1:ℝ) :=
      sum_le_sum fun T hT => hw T (mem_filter.mp hT).1
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card hh).trans (card_biUnion_le.trans
        ((sum_le_sum hB).trans_eq (by simp)))

end NormalNumbers.SqrtTwoRoutes.CantorLargeDivisors
