/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GapExplicit
import Mathlib.Combinatorics.Additive.Energy

/-!
# A linear-frequency covering transfer and a shorter unconditional baseline

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `hit`: frequencies below `2n` only.  If the normalized nonzero subset-sum coefficients are at
  most `1/(8n)`, some subset sum lies within `1/n` of any target.  No hit means `|D_n| ≤ n/2` at
  every sample, so `mean |D_n|^4 ≤ (n²/4) mean |D_n|²`, against the additive energy of `[0, n)`.
* `explicit_cover`: with `EscapeBlocks.coef_bound_fejer`, unconditionally
  `CoverAt ((m+7) 2^(11(m+9))) m`.

**POSITIVE (kernel), unconditional.**  The base-two exponent slope drops from `22`
(`GapExplicit.explicit_cover`, `(2m+13) 2^(22m+165)`) to `11`.  Both are exponential; the
near-linear rate stays open.  The `1/(3n)` trigonometric-minorant version is a paper derivation
only.
-/

namespace NormalNumbers.SqrtTwoRoutes.LinearCutoff
open EscapeBlocks Finset Complex
open scoped BigOperators

private def diagonal {α : Type*} (A : Finset α) (f : α → ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card

private noncomputable def D (n : ℕ) (t : ℝ) := ∑ j ∈ range n, ee (j*t)

/-- A Gram estimate permitting repeated frequencies; collisions contribute the diagonal mass. -/
private theorem gram {α β : Type*} (A : Finset α) (f : α → ℕ) (X : Finset β) (p : β → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hcoef : ∀ i ∈ A, ∀ j ∈ A, f i ≠ f j →
      ‖∑ x ∈ X, ee (((f i : ℝ)-f j)*p x)‖ ≤ X.card*ε) :
    |(∑ x ∈ X, ‖∑ i ∈ A, ee (f i*p x)‖^2) - X.card*(diagonal A f : ℝ)| ≤
        X.card*ε*(A.card:ℝ)^2 := by
  classical
  let B := A ×ˢ A
  let d := fun t : α × α => (f t.1 : ℝ) - f t.2
  have expand (x : β) : ‖∑ i ∈ A, ee (f i*p x)‖^2 =
      ∑ t ∈ B, (ee (d t*p x)).re := by
    rw [←Complex.normSq_eq_norm_sq, ←Complex.ofReal_re (normSq _), ←Complex.mul_conj,
      map_sum, sum_mul_sum, Complex.re_sum, Finset.sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [←ee_neg,←ee_add]; dsimp [d]; congr 2; ring
  let diag := fun t : α × α => if f t.1 = f t.2 then (X.card:ℝ) else 0
  have hd : (∑ t ∈ B, diag t) = X.card*(diagonal A f:ℝ) := by
    simp [diag, B, diagonal, ← Finset.sum_filter, mul_comm]
  have bound (t) (ht : t ∈ B) : |(∑ x ∈ X, (ee (d t*p x)).re) - diag t| ≤ X.card*ε := by
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    by_cases he : f t.1 = f t.2
    · simp [diag,d,he,ee]; positivity
    · simp only [diag,if_neg he,sub_zero]
      rw [←Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans (hcoef _ hi _ hj he)
  simp_rw [expand]
  rw [sum_comm, ←hd, ←sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ ∈ B, (X.card:ℝ)*ε := sum_le_sum bound
       _ = _ := by simp [B]; ring

private theorem pair_diag (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^3 / 2 ≤ diagonal (range n ×ˢ range n) (fun p => p.1+p.2) := by
  have h := card_sq_le_card_mul_addEnergy (range n) (range n) (range (2*n))
  rw [filter_eq_self.mpr (by
      intro p hp; obtain ⟨h1,h2⟩ := mem_product.mp hp; simp_all only [mem_range]; omega),
    card_product,card_range,card_range,addEnergy_eq_card_filter] at h
  change (n*n)^2 ≤ 2*n*diagonal (range n ×ˢ range n) (fun p => p.1+p.2) at h
  have h' : ((n:ℝ)*n)^2 ≤ 2*n*(diagonal (range n ×ˢ range n) (fun p => p.1+p.2):ℝ) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ (by exact_mod_cast hn)
  linarith only [h']

private theorem single_diag (n : ℕ) : diagonal (range n) id = n := by
  classical
  have : ((range n ×ˢ range n).filter fun p => p.1 = p.2) = (range n).diag := by
    ext p; simp [and_assoc]; aesop
  simp [diagonal,this]

/-- Linear frequency cutoff: uniform coefficient bound 1/(8n), frequencies below 2n,
forces a hit at circle distance strictly less than 1/n from every target. -/
theorem hit (I : Finset ℕ) (θ : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hcoef : ∀ h : ℕ, 1 ≤ h → h < 2*n →
       ‖∑ S ∈ I.powerset, ee (h * ∑ j ∈ S, θ j)‖ ≤ 2^I.card*(1/(8*(n:ℝ)))) (z : ℝ) :
    ∃ S ∈ I.powerset, dn ((∑ j ∈ S, θ j)-z) < 1/(n:ℝ) := by
  classical
  let X := I.powerset
  let p := fun S : Finset ℕ => (∑ j ∈ S, θ j)-z
  let ε : ℝ := 1/(8*(n:ℝ))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hX : (0:ℝ) < X.card := by simp [X,card_powerset]
  have cf (i j : ℕ) (hi : i < 2*n) (hj : j < 2*n) (hne : i ≠ j) :
      ‖∑ S ∈ X, ee (((i:ℝ)-j)*p S)‖ ≤ X.card*ε := by
    have hh := coef_signed I θ (2*n) ε hcoef i j hi hj hne
    have e (S : Finset ℕ) : ee (((i:ℝ)-j)*p S) =
        ee (-(((i:ℝ)-j)*z)) * ee (((i:ℝ)-j)*∑ a ∈ S, θ a) := by
      rw [←ee_add]; dsimp [p]; congr 1; ring
    simp only [e,←mul_sum,norm_mul,norm_ee,one_mul]
    simpa [X] using hh
  let A := range n ×ˢ range n
  have key (i) (h : i ∈ A) : i.1+i.2 < 2*n := by
    obtain ⟨h1,h2⟩ := mem_product.mp h; simp only [mem_range] at h1 h2; omega
  have lo := (abs_le.mp (gram A (fun i => i.1+i.2) X p ε he
    (fun i hi j hj => cf _ _ (key i hi) (key j hj)))).1
  have up := (abs_le.mp (gram (range n) id X p ε he
    (fun i hi j hj => cf i j (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hj; omega)))).2
  have d4 (S : Finset ℕ) : (∑ i ∈ A, ee (((i.1+i.2:ℕ):ℝ)*p S)) = D n (p S)^2 := by
    rw [sq,D,sum_mul_sum,Finset.sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [←ee_add]; push_cast; congr 1; ring
  simp only [A,card_product,card_range,Nat.cast_mul] at lo
  simp only [A] at d4
  simp_rw [d4,norm_pow] at lo
  change (∑ S ∈ X, ‖D n (p S)‖^2) - X.card*(diagonal (range n) id:ℝ) ≤ _ at up
  rw [single_diag, card_range] at up
  by_contra! hmiss
  have hb (S) (hS : S ∈ X) : ‖D n (p S)‖ ≤ n/2 := by
    have hb := dirichlet_bound n (p S) (1/(n:ℝ)) (by positivity) (hmiss S hS)
    unfold D
    rwa [show 1 / (2 * (1 / (n:ℝ))) = (n:ℝ)/2 by field_simp] at hb
  have upper : (∑ S ∈ X, (‖D n (p S)‖^2)^2) ≤ (n/2:ℝ)^2 * ∑ S ∈ X, ‖D n (p S)‖^2 := by
    rw [mul_sum]; apply sum_le_sum; intro S hS
    simpa only [sq (‖D n (p S)‖^2)] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb S hS) 2) (sq_nonneg _)
  have hd := mul_le_mul_of_nonneg_left (pair_diag n hn) hX.le
  have hε : ε * (n:ℝ) = 1/8 := by dsimp [ε]; field_simp
  have up' := mul_le_mul_of_nonneg_left up (sq_nonneg ((n:ℝ)/2))
  have hp : 0 < (X.card:ℝ)*(n:ℝ)^3 := by positivity
  nlinarith only [lo,upper,hd,up',hp,show (X.card:ℝ)*n^3*(ε*n-1/8) = 0 by rw [hε]; ring]

/-- Every interval of the requested width is hit, using about 2^(11m) base-four positions. -/
theorem explicit_cover (m : ℕ) : GapSieve.CoverAt ((m+7)*2^(11*(m+9))) m := by
  let k := m+6
  let n : ℕ := 2^k
  let t := 11*(k+3)
  let I := Ico 0 (blk 0 k t)
  let θ := fun j : ℕ => ((4^j:ℕ):ℝ) / ((1:ℕ)*Real.sqrt 2)
  have hn : 0 < n := Nat.two_pow_pos _
  have hcoef (h : ℕ) (hh : 1 ≤ h) (hlt : h < 2*n) :
      ‖∑ S ∈ I.powerset, ee (h * ∑ j ∈ S, θ j)‖ ≤ 2^I.card*(1/(8*(n:ℝ))) := by
    have hfour : n ≤ 4^k := Nat.pow_le_pow_left (by decide) _
    have hc := coef_bound_fejer 1 h 0 k (by decide) hh (by omega) t
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (SplitShell.pow_eleven (k+3)).trans_eq
    simp [n, pow_add]; ring
  intro x
  let δ := 1/(n:ℝ)
  let z := x+δ
  obtain ⟨S,hS,hnear⟩ := hit I θ n hn hcoef z
  have hu := EffectiveWitness.blk_add_lt 0 k t
  have hsub : S ⊆ range ((m+7)*2^(11*(m+9))) := by
    intro j hj
    have hu' := (mem_Ico.mp (mem_powerset.mp hS hj)).2
    simp only [zero_add] at hu
    rw [show (k+1)*2^t = (m+7)*2^(11*(m+9)) by rfl] at hu
    change j < blk 0 k t at hu'
    exact mem_range.mpr (hu'.trans_le ((by omega : blk 0 k t ≤ blk 0 k t+k+1).trans hu))
  have hsum : (∑ j ∈ S, θ j) = (PrimeAvgDecay.Fv S:ℝ)/Real.sqrt 2 := by
    dsimp [θ]; rw [←sum_div]; simp [PrimeAvgDecay.Fv]
  rw [hsum] at hnear
  obtain ⟨hl,hr⟩ := abs_lt.mp hnear
  have hw : 1/(2:ℝ)^(m+5) = 2*δ := by
    dsimp [δ,n,k]; push_cast
    rw [show (2:ℝ)^(m+6) = 2^(m+5)*2 from pow_succ _ _]
    generalize (2:ℝ)^(m+5) = v
    simp [div_eq_mul_inv]
  refine ⟨S, mem_powerset.mpr hsub, -round ((PrimeAvgDecay.Fv S:ℝ)/Real.sqrt 2-z), ?_, ?_⟩
  · push_cast; dsimp [z,δ] at hl ⊢; linarith
  · push_cast; rw [hw]; dsimp [z,δ] at hr ⊢; linarith

end NormalNumbers.SqrtTwoRoutes.LinearCutoff
