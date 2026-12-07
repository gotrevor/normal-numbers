/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord

/-!
# Sums of distinct powers of four, rotated by an irrational

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").
`dense_cantor_rotation` is ported from `DiagSource.return_ge`
to `FurstenbergWord.doubling_escape` (same content) and Mathlib's `norm_nsmul_le`.

`dense_cantor_rotation`: for irrational `α`, the sums `∑_{i ∈ S} 4^i α` over finite sets `S` of
exponents `≥ N` are dense on the circle (an escape criterion for the additive closure).
`sum_four_no_pair`: a sum of distinct powers of four has no two adjacent ones in binary.
`sqrtTwo_witness`: for every `P > 0`, `N` and `m` there are a fibbinary `F > N` and `y ≡ 1 (mod P)`
with `F < y √2` and `2^m (y √2 - F) < 1/4`, which is `AllPhasePell.FibApprox`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation
open Set Filter Topology Finset NormalNumbers.SqrtTwoRoutes

def sums (w : ℕ → UnitAddCircle) (N : ℕ) : Set UnitAddCircle :=
  {x | ∃ S : Finset ℕ, (∀ i ∈ S, N ≤ i) ∧ ∑ i ∈ S, w i = x}

private def limits (w : ℕ → UnitAddCircle) : AddSubmonoid UnitAddCircle where
  carrier := {x | ∀ N, x ∈ closure (sums w N)}
  zero_mem' N := subset_closure ⟨∅, by simp, by simp⟩
  add_mem' := by
    intro x y hx hy N
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨u,⟨S,hS,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (hx N) (ε/2) (by positivity)
    let M := max N (S.sup id + 1)
    obtain ⟨v,⟨T,hT,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (hy M) (ε/2) (by positivity)
    have hd : Disjoint S T := Finset.disjoint_left.mpr fun i hi hi' => by
      have h1 : i ≤ S.sup id := le_sup (f := id) hi
      have h2 := hT i hi'; dsimp [M] at h2; omega
    refine ⟨_,⟨S ∪ T,fun i hi => ?_,sum_union hd⟩,
      (dist_add_add_le _ _ _ _).trans_lt (by linarith only [hu,hv])⟩
    rcases mem_union.mp hi with h|h
    · exact hS i h
    · exact (le_max_left _ _).trans (hT i h)

private theorem dense_of_escape (w : ℕ → UnitAddCircle)
    (hw : ∀ H : ℕ, H ≠ 0 → ∀ N : ℕ, ∃ j ≥ N, (1:ℝ)/8 ≤ ‖H • w j‖)
    (N : ℕ) : Dense (sums w N) := by
  let M := limits w
  have hgen : Dense (AddSubgroup.closure (M : Set UnitAddCircle) : Set UnitAddCircle) := by
    apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
    intro a ha hG
    choose j hj hb using hw (addOrderOf a) ha
    obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq (fun k => w (j k))
    have hpM : p ∈ M := by
      intro n
      apply isClosed_closure.mem_of_tendsto hp
      filter_upwards [eventually_ge_atTop n] with k hk
      apply subset_closure
      exact ⟨{j (φ k)}, by simpa using hk.trans ((hφ.id_le k).trans (hj _)), by simp⟩
    have hbad : (1:ℝ)/8 ≤ ‖addOrderOf a • p‖ := by
      apply ge_of_tendsto
        (Continuous.tendsto (continuous_norm.comp (continuous_nsmul (addOrderOf a))) p |>.comp hp)
      exact Eventually.of_forall fun k => hb (φ k)
    have hpG := AddSubgroup.subset_closure (G := UnitAddCircle) hpM
    rw [hG] at hpG
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hpG
    rw [←hk,smul_comm,addOrderOf_nsmul_eq_zero,zsmul_zero,norm_zero] at hbad
    norm_num at hbad
  have hM := (dense_addSubmonoidClosure_iff_addSubgroupClosure.mpr hgen)
  rw [AddSubmonoid.closure_eq] at hM
  intro z
  exact closure_minimal (s := (M : Set UnitAddCircle)) (fun p hp => hp N) isClosed_closure (hM z)

def weight (α : ℝ) (j : ℕ) : UnitAddCircle := ((4:ℝ)^j*α : ℝ)

private theorem smul_weight (α : ℝ) (H j : ℕ) :
    H • weight α j = (((4:ℝ)^j*(H*α) : ℝ) : UnitAddCircle) := by
  unfold weight
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]; congr 1; ring

/-- Rotating finite sums of distinct powers of four by any irrational visits
every open arc, even if all exponents below N are forbidden. -/
theorem dense_cantor_rotation {α : ℝ} (hα : Irrational α) (N : ℕ) :
    Dense (sums (weight α) N) := by
  apply dense_of_escape
  intro H hH B
  obtain ⟨n,hn,hq⟩ := FurstenbergWord.doubling_escape (hα.natCast_mul hH) (H := 1) one_pos (2*B)
  refine ⟨n/2,by omega,?_⟩
  rw [smul_weight]
  let z := (4:ℝ)^(n/2)*(H*α)
  have he : (1:ℕ)*(2:ℝ)^n*(H*α) = ((2^(n%2) : ℕ) : ℝ)*z := by
    dsimp [z]
    push_cast
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,one_mul,←mul_assoc (2^(n%2) : ℝ),←pow_add]
    rw [show n%2+2*(n/2)=n by omega]
  rw [he, ← nsmul_eq_mul, AddCircle.coe_nsmul] at hq
  have hb : ‖(2^(n%2)) • ((z : ℝ) : UnitAddCircle)‖
      ≤ ((2^(n%2) : ℕ) : ℝ) * ‖((z : ℝ) : UnitAddCircle)‖ :=
    norm_nsmul_le
  have hsmall : ((2^(n%2) : ℕ) : ℝ) ≤ 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]
  change 1/8 ≤ ‖(z : UnitAddCircle)‖
  have h0 : 0 ≤ ‖(z : UnitAddCircle)‖ := norm_nonneg _
  nlinarith

private theorem sum_weight (S : Finset ℕ) (α : ℝ) :
    ∑ i ∈ S, weight α i = ((((∑ i ∈ S, 4^i : ℕ) : ℝ)*α : ℝ) : UnitAddCircle) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,ih]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul,AddCircle.coe_add,weight]

theorem sum_four_no_pair (S : Finset ℕ) :
    let F := ∑ i ∈ S, (4:ℕ)^i
    F &&& (F >>> 1) = 0 := by
  dsimp only
  let I := S.image fun i => 2*i
  have he : ∑ i ∈ S, (4:ℕ)^i = ∑ j ∈ I, 2^j := by
    rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega : Set.InjOn (fun i : ℕ => 2*i) S)]
    apply sum_congr rfl
    intro i _
    rw [pow_mul]; rfl
  rw [he]
  let F := ∑ j ∈ I, 2^j
  have even (j : ℕ) (hb : F.testBit j = true) : 2 ∣ j := by
    have hj : j ∈ F.bitIndices.toFinset := by simpa using hb
    rw [show F.bitIndices.toFinset = I from Finset.toFinset_bitIndices_sum_two_pow I] at hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact dvd_mul_right _ _
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit]
  change (F.testBit j && F.testBit (1+j)) = false
  by_cases hj : F.testBit j = true
  · have h1 := even j hj
    have h2 : ¬F.testBit (1+j) = true := fun h => by have := even _ h; omega
    simp [hj,h2]
  · simp [hj]

/-- Every open unit interval is hit by an integer with no adjacent binary ones,
made from the permitted powers of four. -/
theorem hit {α : ℝ} (hα : Irrational α) (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ S : Finset ℕ, (∀ i ∈ S, N ≤ i) ∧
      Int.fract (((∑ i ∈ S, 4^i : ℕ) : ℝ)*α) ∈ Set.Ioo a b := by
  obtain ⟨z,⟨S,hS,rfl⟩,hz⟩ := (dense_cantor_rotation hα N).exists_mem_open
    (FurstenbergWord.cyl_open a b) ((Set.nonempty_Ioo.mpr hab).image _)
  exact ⟨S,hS,(FurstenbergWord.mem_cyl ha hb).mp (sum_weight S α ▸ hz)⟩

/-- One-sided approximation by a positive integer congruent to one modulo P.
The multiplier F is arbitrarily large and contains no adjacent binary ones. -/
theorem approximate {α : ℝ} (hα : Irrational α) (hα0 : 0 < α)
    (P N : ℕ) (hP : 0 < P) (η : ℝ) (hη : 0 < η) :
    ∃ F y : ℕ, N < F ∧ F &&& (F >>> 1) = 0 ∧ 0 < y ∧ Nat.Coprime y P ∧
      (∃ k : ℕ, y = 1+P*k) ∧ 0 < (y : ℝ)-F*α ∧ (y : ℝ)-F*α < η := by
  let d := min (1/2 : ℝ) η
  have hd : 0 < d := lt_min (by norm_num) hη
  have hd1 : d ≤ 1/2 := min_le_left _ _
  have hdη : d ≤ η := min_le_right _ _
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hp1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨S,hS,hfr⟩ := hit (hα.div_natCast hP.ne') N
    (a := (1-d)/P) (b := 1/P) (by positivity [show 0 < 1-d by linarith])
    ((div_lt_div_iff_of_pos_right hp).mpr (by linarith)) ((div_le_one hp).mpr hp1)
  let F := ∑ i ∈ S, (4:ℕ)^i
  let t := (F:ℝ)*(α/P)
  change Int.fract t ∈ Set.Ioo ((1-d)/P) (1/P) at hfr
  have hS' : S.Nonempty := by
    by_contra! hs
    have ht : t = 0 := by simp [t,F,hs]
    rw [ht,Int.fract_zero] at hfr
    have hpos : 0 < (1-d)/(P:ℝ) := div_pos (by linarith) hp
    linarith [hfr.1]
  obtain ⟨i,hi⟩ := hS'
  have hF : N < F := (hS i hi).trans_lt (Finset.lt_geomSum_of_mem (by decide : 2 ≤ 4) hi)
  let k := ⌊t⌋₊
  refine ⟨F,1+P*k,hF,sum_four_no_pair S,by omega,
    (Nat.coprime_add_mul_left_left 1 P k).mpr (by simp),⟨k,rfl⟩,?_⟩
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have he : (k:ℝ) = t-Int.fract t := by
    rw [show (k:ℝ) = (⌊t⌋ : ℤ) from natCast_floor_eq_intCast_floor ht0,Int.fract]; ring
  have hf : (P:ℝ)*t = F*α := by dsimp [t]; field_simp
  have hlo := (div_lt_iff₀ hp).mp hfr.1
  have hhi := (lt_div_iff₀ hp).mp hfr.2
  push_cast; rw [he]
  constructor <;> nlinarith only [hlo,hhi,hf,hdη]

theorem sqrtTwo_witness (P N m : ℕ) (hP : 0 < P) :
    ∃ F y : ℕ, N < F ∧ F &&& (F >>> 1) = 0 ∧ 0 < y ∧ Nat.Coprime y P ∧
      (∃ k : ℕ, y = 1+P*k) ∧ (F:ℝ) < y * Real.sqrt 2 ∧
      (2:ℝ)^m * (y * Real.sqrt 2 - F) < 1/4 := by
  have h : 0 < Real.sqrt 2 := by positivity
  obtain ⟨F,y,hF,hb,hy,hcop,hmod,hlo,hhi⟩ :=
    approximate irrational_sqrt_two.inv (inv_pos.mpr h) P N hP
      ((1/4) / (2:ℝ)^m / Real.sqrt 2) (by positivity)
  have he : ((y:ℝ) - F * (Real.sqrt 2)⁻¹) * Real.sqrt 2 = y * Real.sqrt 2 - F := by
    field_simp
  have ha := mul_pos hlo h
  have hb' := (lt_div_iff₀ h).mp hhi
  rw [he] at ha hb'
  exact ⟨F,y,hF,hb,hy,hcop,hmod,by linarith,by
    simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0:ℝ)<2^m)).mp hb'⟩

end NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation
