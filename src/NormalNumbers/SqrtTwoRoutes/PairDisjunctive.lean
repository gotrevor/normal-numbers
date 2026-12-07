/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConditionalDisjunctive
import NormalNumbers.WallRational
import NormalNumbers.Barriers.Siblings

/-!
# A pair covering every word is a disjunctive stream

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

The question: can the pair be stepped to disjunctivity?
`mul_iff`: multiplication by a positive integer preserves and
reflects disjunctivity in every base.  `word_cover_iff`: every word occurring in `x` or `y` iff
`x` or `y` is disjunctive (concatenate a missing word of each).  `pair_word_cover_iff`: so every
word occurring in `x` or `m x` iff `x` is disjunctive.  `five_bits`: `01011` in `x` or `3x` at `n`
gives `11` in `x` at `n + i`, `i ≤ 3`.  Weight: exact reformulations; by
`PairWordIntermediary` the word premise is positive-entropy for every word that forces
single-stream `11`, so it is as hard as the single-stream question.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairDisjunctive
open NormalNumbers Set

private theorem coe_mul (m : ℕ) (x : ℝ) :
    ((m*x : ℝ) : DisjunctiveCircle) = m • (x : DisjunctiveCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private theorem orbit_mul (b m : ℕ) (x : ℝ) (n : ℕ) :
    circleOrbit b (m*x) n = m • circleOrbit b x n := by
  simp only [circleOrbit, circleFlow_apply, coe_mul, smul_smul]
  rw [Nat.mul_comm]

/-- The base-b orbit is dense exactly when its positive integer multiple is. -/
theorem mul_iff (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (x : ℝ) :
    IsDisjunctive b (m*x) ↔ IsDisjunctive b x := by
  let K := closure (range (circleOrbit b x))
  let f : DisjunctiveCircle → DisjunctiveCircle := (m • ·)
  have compactK : IsCompact K := isClosed_closure.isCompact
  have cont : Continuous f := continuous_nsmul m
  have coverage (h : IsDisjunctive b (m*x)) : ∀ z, z ∈ f '' K := by
    intro z
    apply closure_minimal (t := f '' K) ?_ (compactK.image cont).isClosed
      ((isDisjunctive_iff_denseRange_circleOrbit _ _).mp h z)
    rintro _ ⟨n,rfl⟩
    exact ⟨_,subset_closure (mem_range_self n), (orbit_mul b m x n).symm⟩
  have scale_ne : (m:ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    obtain ⟨w,hw⟩ := Barriers.Siblings.LogNormalWitness.exists_isNormal b hb
    obtain ⟨y,hy,yw⟩ := coverage h (w : DisjunctiveCircle)
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective y
    change m • (t : DisjunctiveCircle) = (w : DisjunctiveCircle) at yw
    rw [← coe_mul] at yw
    have hz : ((m*t-w : ℝ) : DisjunctiveCircle) = 0 := by
      rw [AddCircle.coe_sub,yw,sub_self]
    obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    simp only [zsmul_eq_mul,mul_one] at hj
    have hn := isNormal_rat_mul_add b hb w (1/(m:ℚ)) ((j:ℚ)/m) (by positivity) hw
    push_cast at hn
    have heq : 1/(m:ℝ)*w + j/m = t := by field_simp; linarith
    rw [heq] at hn
    have hd := (isDisjunctive_iff_denseRange_circleOrbit b t).mp (hn.isDisjunctive hb)
    apply (isDisjunctive_iff_denseRange_circleOrbit b x).mpr
    intro z
    apply closure_minimal (t := K) ?_ isClosed_closure (hd z)
    rintro _ ⟨n,rfl⟩
    have step : MapsTo ((b^n) • · : DisjunctiveCircle → DisjunctiveCircle)
        (range (circleOrbit b x)) (range (circleOrbit b x)) := by
      rintro _ ⟨k,rfl⟩
      exact ⟨n+k,by simp [circleOrbit, circleFlow_apply, pow_add, smul_smul]⟩
    simpa only [circleOrbit,circleFlow_apply,K] using step.closure (continuous_nsmul _) hy
  · intro h
    have hd := (isDisjunctive_iff_denseRange_circleOrbit b x).mp h
    apply (isDisjunctive_iff_denseRange_circleOrbit b _).mpr
    have onto : Function.Surjective f := by
      intro z
      obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective z
      exact ⟨((w/m : ℝ) : DisjunctiveCircle),by
        change m • _ = _
        rw [← coe_mul]; congr 1; field_simp⟩
    have H := onto.denseRange.comp hd cont
    change DenseRange (fun n => circleOrbit b (m*x) n)
    simpa only [Function.comp_def, orbit_mul, f] using H

/-- If every word occurs somewhere in the pair, one stream contains every word. -/
theorem word_cover_iff (b : ℕ) (hb : 2 ≤ b) (x y : ℝ) :
    (∀ w : List ℕ, (∀ a ∈ w, a < b) →
      ∃ n, OccursAt b x w n ∨ OccursAt b y w n) ↔
    IsDisjunctive b x ∨ IsDisjunctive b y := by
  rw [isDisjunctive_iff_forall_occursAt b hb x, isDisjunctive_iff_forall_occursAt b hb y]
  constructor
  · intro H
    by_contra! bad
    obtain ⟨u,hu,missU⟩ := bad.1
    obtain ⟨v,hv,missV⟩ := bad.2
    obtain ⟨n,hit | hit⟩ := H (u++v) (fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a))
    · apply missU n
      intro j hj
      have hhit := hit j (by simp; omega)
      rw [List.getElem_append_left hj] at hhit
      exact hhit
    · apply missV (n+u.length)
      intro j hj
      have hh := hit (u.length+j) (by simp; omega)
      simpa [List.getElem_append_right, Nat.add_assoc] using hh
  · rintro (H | H) w hw
    · obtain ⟨n,hn⟩ := H w hw
      exact ⟨n,Or.inl hn⟩
    · obtain ⟨n,hn⟩ := H w hw
      exact ⟨n,Or.inr hn⟩

/-- Target words may choose either stream independently. -/
theorem pair_word_cover_iff (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (x : ℝ) :
    (∀ w : List ℕ, (∀ d ∈ w, d < b) →
      ∃ n, OccursAt b x w n ∨ OccursAt b (m*x) w n) ↔ IsDisjunctive b x := by
  rw [word_cover_iff b hb, mul_iff b m hb hm, or_self]

private theorem extract_pair {x : ℝ} {w : List ℕ} {n i : ℕ}
    (hit : OccursAt 2 x w n) (hi : i+1 < w.length)
    (h0 : w[i]? = some 1) (h1 : w[i+1]? = some 1) :
    OccursAt 2 x [1,1] (n+i) := by
  have a := hit i (by omega)
  have c := hit (i+1) hi
  rw [List.getElem?_eq_getElem (by omega : i < w.length)] at h0
  rw [List.getElem?_eq_getElem hi] at h1
  intro j hj
  change j < 2 at hj
  interval_cases j <;> simp_all [Nat.add_assoc]

/-- An occurrence of 01011 on either stream forces an occurrence of 11
on the original stream within that same five-digit window. -/
theorem five_bits (x : ℝ) (n : ℕ)
    (h : OccursAt 2 x [0,1,0,1,1] n ∨ OccursAt 2 (3*x) [0,1,0,1,1] n) :
    ∃ i ≤ 3, OccursAt 2 x [1,1] (n+i) := by
  rcases h with h | h
  · exact ⟨3,by decide,extract_pair h (by decide) (by decide) (by decide)⟩
  let u := orbit 2 x n
  let v := orbit 2 (3*x) n
  have hu := orbit_mem_Ico 2 x n
  have hv := (occursAt_iff_orbit_mem 2 (by decide) _ _ (by decide) n).mp h
  change u ∈ Ico 0 1 at hu
  have hv' : v ∈ Ico ((11:ℝ)/32) ((12:ℝ)/32) := by
    dsimp [v]
    norm_num [blockNatVal,List.foldl,Set.mem_Ico] at hv ⊢
    exact hv
  have circ : ((3*u-v : ℝ) : DisjunctiveCircle) = 0 := by
    rw [AddCircle.coe_sub,show (3:ℝ)*u = (3:ℕ)*u by norm_num,coe_mul]
    change _ - (orbit 2 (3*x) n : DisjunctiveCircle) = 0
    apply sub_eq_zero.mpr
    simpa only [u,circleOrbit_eq_coe_orbit,Nat.cast_ofNat] using (orbit_mul 2 3 x n).symm
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp circ
  simp only [zsmul_eq_mul,mul_one] at hk
  have kl : (-1:ℝ) < k := by linarith [hu.1,hv'.2]
  have kr : (k:ℝ) < 3 := by linarith [hu.2,hv'.1]
  have kl' : -1 < k := by exact_mod_cast kl
  have kr' : k < 3 := by exact_mod_cast kr
  interval_cases k
  · have A : OccursAt 2 x [0,0,0,1,1] n := by
      apply (occursAt_iff_orbit_mem 2 (by decide) _ _ (by decide) n).mpr
      norm_num [blockNatVal,List.foldl, Set.mem_Ico]
      change _ ≤ u ∧ u < _
      constructor <;> norm_num at hk ⊢ <;> linarith [hv'.1,hv'.2]
    exact ⟨3,by decide,extract_pair A (by decide) (by decide) (by decide)⟩
  · have A : OccursAt 2 x [0,1,1,1,0] n := by
      apply (occursAt_iff_orbit_mem 2 (by decide) _ _ (by decide) n).mpr
      norm_num [blockNatVal,List.foldl, Set.mem_Ico]
      change _ ≤ u ∧ u < _
      constructor <;> norm_num at hk ⊢ <;> linarith [hv'.1,hv'.2]
    exact ⟨1,by decide,extract_pair A (by decide) (by decide) (by decide)⟩
  · have A : OccursAt 2 x [1,1,0,0,1] n := by
      apply (occursAt_iff_orbit_mem 2 (by decide) _ _ (by decide) n).mpr
      norm_num [blockNatVal,List.foldl, Set.mem_Ico]
      change _ ≤ u ∧ u < _
      constructor <;> norm_num at hk ⊢ <;> linarith [hv'.1,hv'.2]
    exact ⟨0,by decide,extract_pair A (by decide) (by decide) (by decide)⟩

end NormalNumbers.SqrtTwoRoutes.PairDisjunctive
