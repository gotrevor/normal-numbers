/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JunctionCriterion

/-!
# The junction converse survives restriction to dyadic translates of `√2`

Read `JunctionCriterion.lean`.

* `Translate α y`: `y = α + p / 2^k` for integers `p` and naturals `k`.
* `shadow`: one translate copies any prescribed finite prefix of all the streams `m x`, `m ≤ M`,
  at once.  `same_tail`: past some `k`, every integer-multiple stream of a translate has the digits
  of the same stream of `α`.
* **`translates_iff`**: requiring the local zero-digit implication of `JunctionCriterion` only on
  the translates of `α` gives exactly `crosses m`.  **`quadratic_iff`**: the same over quadratic
  irrationals.

**Weight.**  Failed multipliers have finite counterexamples with exactly the eventual digits of
`√2`, though the witness may change with the requested margin.  Nothing here is a counterexample
at `√2` itself, and the named-`√2` endpoint still uses arithmetic that varying the translate loses.
-/

namespace NormalNumbers.SqrtTwoRoutes.DyadicJunction
open NormalNumbers TriplePin PairSqrtCount JunctionCriterion

/-- All dyadic translates have exactly the same fractional tail after a finite position. -/
def Translate (α y : ℝ) : Prop := ∃ (p : ℤ) (k : ℕ), y = α + p / 2^k

private theorem dense_right (α x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ y, Translate α y ∧ x ≤ y ∧ y < x+δ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 2)
  let q : ℝ := 2^k
  have hq : 0 < q := by dsimp [q]; positivity
  have size : 1 < δ*q := by
    have := (div_lt_iff₀ hd).mp hk
    simpa [q,mul_comm] using this
  let p : ℤ := ⌊q*(x-α)⌋+1
  have up : q*(x-α) < p := by simp [p]
  have down : (p:ℝ) ≤ q*(x-α)+1 := by dsimp [p]; push_cast; linarith [Int.floor_le (q*(x-α))]
  refine ⟨α+p/q,⟨p,k,rfl⟩,?_,?_⟩
  · have := (lt_div_iff₀ hq).mpr (show (x-α)*q < p by linarith [mul_comm q (x-α)])
    linarith
  · have h := (div_lt_iff₀ hq).mpr (show (p:ℝ)<(x+δ-α)*q by nlinarith only [down,size])
    linarith

private theorem stable_floors (x : ℝ) (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ y, x ≤ y → y < x+δ → ∀ j ≤ K, ⌊(j:ℝ)*y⌋ = ⌊(j:ℝ)*x⌋ := by
  induction K with
  | zero => exact ⟨1,by norm_num,fun y _ _ j hj => by simp [show j=0 by omega]⟩
  | succ K ih =>
    obtain ⟨δ,hd,old⟩ := ih
    let c : ℝ := (K+1:ℕ)
    have cp : 0 < c := by dsimp [c]; positivity
    let ε := (⌊c*x⌋+1-c*x)/c
    have ep : 0 < ε := div_pos (by linarith [Int.lt_floor_add_one (c*x)]) cp
    refine ⟨min δ ε,lt_min hd ep,fun y hxy hy j hj => ?_⟩
    rcases le_or_gt j K with small|large
    · exact old y hxy (by linarith [min_le_left δ ε]) j small
    have eq : j=K+1 := by omega
    subst j
    change ⌊c*y⌋ = ⌊c*x⌋
    apply Int.floor_eq_iff.mpr
    constructor
    · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left hxy cp.le)
    · have h : y-x < ε := by linarith [min_le_right δ ε]
      have hc := (lt_div_iff₀ cp).mp h
      linarith [mul_comm (y-x) c]

private theorem column (w : ℝ) (j : ℕ) :
    (dg w j : ℤ) = ⌊2^(j+1)*w⌋ - 2*⌊2^j*w⌋ := by
  rw [dg_eq_floor,Int.fract]
  rw [show 2*((2:ℝ)^j*w-⌊(2:ℝ)^j*w⌋) = 2^(j+1)*w - ((2*⌊(2:ℝ)^j*w⌋:ℤ):ℝ) by
    push_cast; ring,Int.floor_sub_intCast]

/-- Every finite simultaneous digit observation of finitely many natural multiples of
x can be matched by one dyadic translate of any specified α. -/
theorem shadow (α x : ℝ) (M T : ℕ) : ∃ y, Translate α y ∧ ∀ m ≤ M, ∀ j ≤ T,
    dg ((m:ℝ)*y) j = dg ((m:ℝ)*x) j := by
  obtain ⟨δ,hd,obs⟩ := stable_floors x (2^(T+1)*M)
  obtain ⟨y,hy,lo,hi⟩ := dense_right α x hd
  refine ⟨y,hy,fun m hm j hj => ?_⟩
  have f (i : ℕ) (le : i ≤ T+1) : ⌊2^i*((m:ℝ)*y)⌋ = ⌊2^i*((m:ℝ)*x)⌋ := by
    have h := obs y lo hi (2^i*m) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) hm)
    push_cast at h
    simpa [mul_assoc] using h
  exact_mod_cast (show (dg ((m:ℝ)*y) j : ℤ) = dg ((m:ℝ)*x) j by
    rw [column,column,f _ (by omega),f _ (by omega)])

theorem same_tail {α y : ℝ} (hy : Translate α y) : ∃ k : ℕ, ∀ m j : ℕ, k ≤ j →
    dg ((m:ℝ)*y) j = dg ((m:ℝ)*α) j := by
  obtain ⟨p,k,rfl⟩ := hy
  refine ⟨k,fun m j hj => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  have eq : (2:ℝ)^(k+s)*(m*(α+p/2^k)) = 2^(k+s)*(m*α) + ((2^s*(m:ℤ)*p:ℤ):ℝ) := by
    push_cast; rw [pow_add]; field_simp
  have h : (dg ((m:ℝ)*(α+p/2^k)) (k+s):ℤ) = dg ((m:ℝ)*α) (k+s) := by
    rw [dg_eq_floor,dg_eq_floor,eq,Int.fract_add_intCast]
  exact_mod_cast h

def blocksOn (P : ℝ → Prop) (m : ℕ) : Prop :=
  ∃ W : ℕ, ∀ (x : ℝ), P x → ∀ a n b : ℕ,
  a+W ≤ n → n+W < b → (∀ i, a ≤ i → i < b → ¬Hit x i) →
  (∀ i, a ≤ i → i < b → ¬(dg ((m:ℝ)*x) i = 1 ∧ dg ((m:ℝ)*x) (i+1) = 1)) →
  dg (3*x) n = 0

theorem translates_iff (α : ℝ) (m : ℕ) : blocksOn (Translate α) m ↔ crosses m := by
  constructor
  · rintro ⟨W,H⟩
    apply requires_hit
    refine ⟨W,fun x a n b ha hb ok none => ?_⟩
    obtain ⟨y,hy,copy⟩ := shadow α x (max 3 m) b
    have one (i : ℕ) (hi : i≤b) : dg y i = dg x i := by
      simpa using copy 1 (by omega) i hi
    have three (i : ℕ) (hi : i≤b) : dg (3*y) i = dg (3*x) i := by
      simpa using copy 3 (by omega) i hi
    have z := H y hy a n b ha hb (fun i il ir => by
      unfold Hit
      rw [one _ (by omega),one _ (by omega),three _ (by omega),three _ (by omega)]
      exact ok i il ir) (fun i il ir => by
        rw [copy m (by omega) i (by omega), copy m (by omega) (i+1) (by omega)]
        exact none i il ir)
    rwa [three n (by omega)] at z
  · intro hm
    obtain ⟨W,h⟩ := forces hm
    exact ⟨W,fun x _ => h x⟩

theorem irrational {α y : ℝ} (ha : Irrational α) (hy : Translate α y) : Irrational y := by
  obtain ⟨p,k,rfl⟩ := hy
  simpa using ha.add_ratCast (q:=(p:ℚ)/2^k)

/-- Irrational real roots of integer quadratics with nonzero leading coefficient. -/
def quadratic (x : ℝ) : Prop := Irrational x ∧ ∃ A B C : ℤ,
  A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0

theorem quadratic_translate {y : ℝ} (hy : Translate (Real.sqrt 2) y) : quadratic y := by
  refine ⟨irrational irrational_sqrt_two hy,?_⟩
  obtain ⟨p,k,rfl⟩ := hy
  let q : ℤ := 2^k
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨q^2,-2*p*q,p^2-2*q^2,by positivity,?_⟩
  have qr : (q:ℝ) = 2^k := by simp [q]
  have nz : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  rw [←qr]
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show (q:ℝ)^4 * ((Real.sqrt 2)^2 - 2) = 0 by rw [Real.sq_sqrt (by norm_num)]; ring]

/-- Restricting the inputs to quadratic irrationals gives the identical multiplier test
for a margin required to work uniformly for that class. -/
theorem quadratic_iff (m : ℕ) : blocksOn quadratic m ↔ crosses m := by
  constructor
  · rintro ⟨W,h⟩
    exact (translates_iff (Real.sqrt 2) m).mp ⟨W,fun y hy => h y (quadratic_translate hy)⟩
  · intro yes
    obtain ⟨W,h⟩ := forces yes
    exact ⟨W,fun y _ => h y⟩

end NormalNumbers.SqrtTwoRoutes.DyadicJunction
