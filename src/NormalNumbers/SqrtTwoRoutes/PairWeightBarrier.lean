/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The formal-weight barrier for the pair-window certificates

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

A pair-window certificate is a form `Φ = Σ v[a,c,e] X^a Y^c W^e`
(`e ≤ 1`); under `W = j + u`, `X = Y - 2ju - u²` its 2-adic support is that of
`Σ expand j v[m] m` in `(u, Y)`.

* `survivingCoeff`: in the lowest `Y` slice, the coefficient of `u^(2a+e)` of the column of largest
  `2a+e` survives (it is `(-1)^a v`).
* `barrier`: at `2r ≤ s`, `r ≤ 1` that surviving adic monomial weighs no more than its own raw
  column, so **no certificate in this basis separates strictly at `δ = 0`** (the endpoint
  `r = s/2`), whatever the degree, height or box.
* `degree_needed`: at `r = (s+δ)/(2+δ)`, an odd top column needs `aδ > 1`.
* `degree_growth`: at `s = 2/3`, `δ = 1/d`, every strictly separating certificate has a column with
  `4a > 2d+1`, i.e. box `D_a ≥ ⌊d/2⌋+1` (`d = 16` needs `D_a ≥ 9`).
* `margin_ceiling`: for the surviving column, `(2+δ) g ≤ (2-s)(aδ - e)`, so the adic margin `g`
  is `O(a_max δ)`; `final_form_margin`, `final_form_identity`: the common rightmost form
  `(u²-Y)²-4Y` has margin exactly `δ/2` at `s = 1-δ/2`.

What this does NOT cover: evaluations that exploit divisibility beyond the formal support, or a
different auxiliary invariant; it bounds this certifier, not the pair question.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairWeightBarrier
open Polynomial
open scoped Polynomial

structure Col where
  a : ℕ
  c : ℕ
  e : ℕ
  deriving DecidableEq

def orderU (m : Col) := 2*m.a+m.e

/-- The outer variable is Y and the inner variable is u. -/
noncomputable def expand (j v : ℤ) (m : Col) : (ℤ[X])[X] :=
  X^m.c * (C (C v) * (X - C (X*(X+C (2*j))))^m.a * C ((X+C j)^m.e))

private noncomputable def shape (j : ℤ) (m : Col) : ℤ[X] :=
  (X*(X+C (2*j)))^m.a * (X+C j)^m.e

private theorem shape_monic (j : ℤ) (m : Col) : (shape j m).Monic :=
  ((monic_X.mul (monic_X_add_C _)).pow _).mul ((monic_X_add_C _).pow _)

private theorem shape_degree (j : ℤ) (m : Col) : (shape j m).natDegree = orderU m := by
  rw [shape, natDegree_mul ((monic_X.mul (monic_X_add_C _)).pow _).ne_zero
    ((monic_X_add_C _).pow _).ne_zero, natDegree_pow, natDegree_pow,
    natDegree_mul X_ne_zero (monic_X_add_C _).ne_zero]
  rw [natDegree_X, natDegree_X_add_C, natDegree_X_add_C]
  simp [orderU]; omega

private theorem slice (j v : ℤ) (m : Col) :
    (expand j v m).coeff m.c = C (v*(-1)^m.a) * shape j m := by
  rw [expand, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, zero_sub, shape, map_mul,
    map_pow, map_neg, map_one]
  rw [neg_eq_neg_one_mul (X*(X+C 2*C j)), mul_pow]
  ring

/-- In the lowest Y slice, its highest u coefficient survives. -/
theorem survivingCoeff (S : Finset Col) (hne : S.Nonempty) (v : Col → ℤ) (j : ℤ)
    (hv : ∀ m ∈ S, v m ≠ 0) (he : ∀ m ∈ S, m.e ≤ 1) :
    ∃ m ∈ S, (∀ t ∈ S, m.c ≤ t.c) ∧
      (∀ t ∈ S, t.c = m.c → orderU t ≤ orderU m) ∧
      (((∑ t ∈ S, expand j (v t) t).coeff m.c).coeff (orderU m)) ≠ 0 := by
  classical
  obtain ⟨b,hb,least⟩ := S.exists_min_image Col.c hne
  let sliceS := S.filter (fun m => m.c = b.c)
  have hb' : b ∈ sliceS := Finset.mem_filter.mpr ⟨hb,rfl⟩
  obtain ⟨m,hm,greatest⟩ := sliceS.exists_max_image orderU ⟨b,hb'⟩
  obtain ⟨hmS,hmc⟩ := Finset.mem_filter.mp hm
  refine ⟨m,hmS,hmc ▸ least,fun t ht h => greatest t (Finset.mem_filter.mpr ⟨ht,h.trans hmc⟩),?_⟩
  · simp only [finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem m hmS]
    · rw [slice, coeff_C_mul, ← shape_degree j m, coeff_natDegree, shape_monic j m, mul_one]
      exact mul_ne_zero (hv m hmS) (pow_ne_zero _ (by decide))
    · intro t ht htm
      by_cases eqc : t.c = m.c
      · have ht' : t ∈ sliceS := Finset.mem_filter.mpr ⟨ht,eqc.trans hmc⟩
        have lt : orderU t < orderU m := by
          have le := greatest t ht'
          have t1 := he t ht
          have m1 := he m hmS
          by_contra! rev
          have eq := le_antisymm le rev
          simp only [orderU] at eq
          obtain ⟨ta,tc,te⟩ := t
          obtain ⟨ma,mc,me⟩ := m
          change 2*ta+te=2*ma+me at eq
          change tc=mc at eqc
          change te ≤ 1 at t1
          change me ≤ 1 at m1
          exact htm (by congr 1 <;> omega)
        rw [← eqc, slice, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rwa [shape_degree]), mul_zero]
      · have gt : m.c < t.c := by have := least t ht; omega
        simp [expand, coeff_X_pow_mul', Nat.not_le_of_lt gt]
/-- No strict formal-weight gap at or below 2r = s inside r ≤ 1. -/
theorem barrier (S : Finset Col) (hne : S.Nonempty) (v : Col → ℤ) (j : ℤ)
    (hv : ∀ m ∈ S, v m ≠ 0) (he : ∀ m ∈ S, m.e ≤ 1)
    (r s : ℝ) (hrs : 2*r ≤ s) (hr : r ≤ 1) :
    ∃ m ∈ S, (((∑ t ∈ S, expand j (v t) t).coeff m.c).coeff (orderU m)) ≠ 0 ∧
      (orderU m : ℝ)*r+2*m.c ≤ (m.a:ℝ)*s+2*m.c+m.e := by
  obtain ⟨m,hm,_,_,nz⟩ := survivingCoeff S hne v j hv he
  refine ⟨m,hm,nz,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg m.a : (0:ℝ) ≤ m.a)
  have h2 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg m.e : (0:ℝ) ≤ m.e)
  simp only [orderU, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h1,h2]

/-- At r=(s+δ)/(2+δ), a strictly separating weight for the surviving
coefficient requires a δ > e.  In particular an odd top degree needs a > 1/δ. -/
theorem degree_needed (m : Col) (s r δ : ℝ) (hs : s < 2)
    (hb : (2+δ)*r = s+δ)
    (gap : (m.a:ℝ)*s+2*m.c+m.e < (orderU m:ℝ)*r+2*m.c) (hd : 0 ≤ δ) :
    (m.e:ℝ) < m.a*δ := by
  simp only [orderU,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gap
  have h := mul_lt_mul_of_pos_right gap (show 0 < 2+δ by linarith)
  have id : ((2*m.a+m.e:ℝ)*r)*(2+δ) = (2*m.a+m.e)*(s+δ) := by
    rw [← hb]; ring
  by_contra! no
  nlinarith only [h,id,mul_nonneg (sub_nonneg.mpr no) (sub_nonneg.mpr hs.le)]

private theorem second_coeff (j : ℤ) (m : Col) (ha : 0 < m.a) (he : m.e = 0) :
    (shape j m).coeff (orderU m - 1) = (m.a:ℤ)*(2*j) := by
  have pos : 0 < (shape j m).natDegree := by
    rw [shape_degree, orderU]; omega
  rw [← shape_degree j m, ← nextCoeff_of_natDegree_pos pos, shape, he, pow_zero, mul_one,
    (monic_X.mul (monic_X_add_C _)).nextCoeff_pow,
    monic_X.nextCoeff_mul (monic_X_add_C _), nextCoeff_X_add_C]
  have hX : (X:ℤ[X]).nextCoeff = 0 := by simpa using nextCoeff_X_add_C (0:ℤ)
  simp [hX]

/-- At slope s=2/3 and delta=1/d, every strictly separating box must
contain a column of X-degree greater than (2d+1)/4.  Integer weights here
are the rational weights multiplied by 6d+3. -/
theorem degree_growth (S : Finset Col) (hne : S.Nonempty) (v : Col → ℤ) (j : ℤ)
    (hj : j ≠ 0) (hv : ∀ m ∈ S, v m ≠ 0) (he : ∀ m ∈ S, m.e ≤ 1) (d : ℕ) (hd : 0 < d)
    (gap : ∀ m ∈ S, ∀ α β : ℕ,
      (((∑ t ∈ S, expand j (v t) t).coeff β).coeff α) ≠ 0 →
      m.a*(4*d+2)+(2*m.c+m.e)*(6*d+3) < α*(2*d+3)+2*β*(6*d+3)) :
    ∃ m ∈ S, 2*d+1 < 4*m.a := by
  classical
  obtain ⟨m,hm,least,greatest,nz⟩ := survivingCoeff S hne v j hv he
  refine ⟨m,hm,?_⟩
  have top := gap m hm _ _ nz
  simp only [orderU] at top
  have me1 := he m hm
  by_cases even : m.e = 0
  · rw [even] at top
    have ha : 0 < m.a := by
      by_contra! hz
      have h0 : m.a = 0 := by omega
      simp [h0] at top
    by_cases near : ∃ t ∈ S, t.c = m.c ∧ orderU t + 1 = orderU m
    · obtain ⟨t,ht,tc,ord⟩ := near
      have te1 := he t ht
      simp only [orderU,even] at ord
      have te : t.e = 1 := by omega
      have ta : m.a = t.a+1 := by omega
      have g := gap t ht _ _ nz
      simp only [orderU,even,te,tc,ta] at g ⊢
      nlinarith only [g]
    · have other (t : Col) (ht : t ∈ S) (htm : t ≠ m) (tc : t.c = m.c) :
          orderU t < orderU m - 1 := by
        have hle := greatest t ht tc
        have hne1 : orderU t + 1 ≠ orderU m := fun h => near ⟨t,ht,tc,h⟩
        have hne2 : orderU t ≠ orderU m := by
          intro eq
          have te1 := he t ht
          simp only [orderU,even] at eq
          obtain ⟨ta,tc',te⟩ := t
          obtain ⟨ma,mc,me⟩ := m
          change 2*ta+te=2*ma+0 at eq
          change tc'=mc at tc
          change te ≤ 1 at te1
          change me = 0 at even
          exact htm (by congr 1 <;> omega)
        omega
      have coeff : (((∑ t ∈ S, expand j (v t) t).coeff m.c).coeff (orderU m-1)) ≠ 0 := by
        simp only [finsetSum_coeff]
        rw [Finset.sum_eq_single_of_mem m hm]
        · rw [slice, coeff_C_mul, second_coeff j m ha even]
          exact mul_ne_zero (mul_ne_zero (hv m hm) (pow_ne_zero _ (by decide)))
            (mul_ne_zero (by exact_mod_cast ha.ne') (mul_ne_zero (by decide) hj))
        · intro t ht htm
          by_cases tc : t.c = m.c
          · have hh := other t ht htm tc
            rw [← tc, slice, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rwa [shape_degree]), mul_zero]
          · have hlt : m.c < t.c := lt_of_le_of_ne (least t ht) (Ne.symm tc)
            simp [expand, coeff_X_pow_mul', Nat.not_le_of_lt hlt]
      have g := gap m hm _ _ coeff
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      simp only [orderU,even,hk] at g ⊢
      have idx : 2*(k+1)+0-1=2*k+1 := by omega
      rw [idx] at g
      nlinarith only [g]
  · have odd : m.e=1 := by omega
    rw [odd] at top
    nlinarith only [top,hd]


/-- If every adic weight exceeds every raw weight by at least g, then the
lowest slice supplies a column that caps g at (2-s)(a*δ-e)/(2+δ). -/
theorem margin_ceiling (S : Finset Col) (hne : S.Nonempty) (v : Col → ℤ) (j : ℤ)
    (hv : ∀ m ∈ S, v m ≠ 0) (he : ∀ m ∈ S, m.e ≤ 1)
    (s r δ g : ℝ) (hd : 0 ≤ δ) (hb : (2+δ)*r = s+δ)
    (gap : ∀ m ∈ S, ∀ α β : ℕ,
      (((∑ t ∈ S, expand j (v t) t).coeff β).coeff α) ≠ 0 →
      (m.a:ℝ)*s+2*m.c+m.e+g ≤ (α:ℝ)*r+2*β) :
    ∃ m ∈ S, (2+δ)*g ≤ (2-s)*((m.a:ℝ)*δ-m.e) := by
  obtain ⟨m,hm,_,_,nz⟩ := survivingCoeff S hne v j hv he
  refine ⟨m,hm,?_⟩
  have h := gap m hm _ _ nz
  simp only [orderU,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  have bound := mul_le_mul_of_nonneg_right h (show 0 ≤ 2+δ by linarith)
  have id : ((2*m.a+m.e:ℝ)*r)*(2+δ) = (2*m.a+m.e)*(s+δ) := by rw [← hb]; ring
  linarith only [bound,id]

/-- The common last polynomial at j=1 has formal adic weight 2 at r=1/2.
Its actual raw maximum at s=1-δ/2 is s+1, so its margin is exactly δ/2
for 0 ≤ δ ≤ 2. -/
theorem final_form_margin (δ : ℝ) (hd : 0 ≤ δ) (hd2 : δ ≤ 2) :
    let s := 1-δ/2
    min (4*(1/2:ℝ)) (min 4 (min (2*(1/2)+2) 2)) -
      max 0 (max s (max (2*s) (max 1 (s+1)))) = δ/2 := by
  dsimp only
  rw [max_eq_right (by linarith : (1:ℝ) ≤ 1-δ/2+1),
    max_eq_right (by linarith : 2*(1-δ/2) ≤ 1-δ/2+1),
    max_eq_right (by linarith : 1-δ/2 ≤ 1-δ/2+1),
    max_eq_right (by linarith : 0 ≤ 1-δ/2+1)]
  norm_num
  ring

theorem final_form_identity (u Y : ℤ) :
    let X := Y-2*u-u^2
    let W := 1+u
    8-8*X+X^2-8*W+4*X*W = u^4+Y^2-2*u^2*Y-4*Y := by dsimp; ring

end NormalNumbers.SqrtTwoRoutes.PairWeightBarrier
