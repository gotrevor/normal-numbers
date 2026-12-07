/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# A positive proportion of Cantor subset sums in every fixed open arc 🎯

The fixed-interval mass estimate for the all-late-cuts sieve.
Abstract over a weight `w : ℕ → UnitAddCircle` whose finite subset sums are dense;
for `w j = 4^j α` that density is `CantorSubsetRotation.dense_cantor_rotation hα 0`
(the hypothesis `DenseSums w` below unfolds to `Dense (CantorSubsetRotation.sums w 0)`).

* **`finite_cover`**: for every nonempty open `U` there is one `J` such that EVERY point `x` has a
  low subset `S ⊆ range J` with `x + Σ_{i ∈ S} w i ∈ U` (the translates `U - Σ_S w` cover the
  compact circle; take a finite subcover).
* **`count_ge`**: for `L ≥ J`, at least `2^(L - J)` subsets `T ⊆ range L` have `Σ_T w ∈ U`
  (for each high subset `H ⊆ [J, L)` choose a low witness for `x = Σ_H w`; `T ∩ [J, L) = H`
  recovers `H`).
* **`mass_ge`**: for `f ≥ 0` on the circle with `c ≤ f` on `U`:
  `c 2^(L - J) ≤ Σ_{T ⊆ range L} f (Σ_T w)`; **`mean_ge`**: normalized,
  `c / 2^J ≤ 2^(-L) Σ_{T ⊆ range L} f (Σ_T w)`.  `J` depends only on `w` and `U`.
* `fourW α j = 4^j α` and **`four_mean_ge`**: the `F = Σ_T 4^j` form,
  `c / 2^J ≤ 2^(-L) Σ_T f (F_T α)`, under `DenseSums (fourW α)`.
* **`periodic_mass`**: the same for a `1`-periodic `f : ℝ → ℝ` (`f ≥ 0`, `f ≥ c` on `(a, b)`),
  unnormalized: `c 2^L / 2^J ≤ Σ_T f (F_T α)` (the form the tent `CantorTent.wT` needs).

Weight.  Elementary compactness and counting; no equidistribution, no rate: `J` comes from a
finite subcover and is not explicit.  Nothing is said about frequencies, resonant or not.
Numeric check: `experiments/cantor_arc_mass_check.py`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorArcMass

open Finset
open scoped Classical

/-- Finite subset sums of `w` are dense (the same set as `sums w 0`). -/
def DenseSums (w : ℕ → UnitAddCircle) : Prop :=
  Dense {x : UnitAddCircle | ∃ S : Finset ℕ, (∀ i ∈ S, 0 ≤ i) ∧ ∑ i ∈ S, w i = x}

/-- **One window `J` serves every starting point.** -/
theorem finite_cover {w : ℕ → UnitAddCircle} (hd : DenseSums w) {U : Set UnitAddCircle}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ℕ, ∀ x : UnitAddCircle, ∃ S ⊆ range J, x + ∑ i ∈ S, w i ∈ U := by
  set V : Finset ℕ → Set UnitAddCircle := fun S => (fun x => x + ∑ i ∈ S, w i) ⁻¹' U
  have hVo : ∀ S, IsOpen (V S) := fun S => hU.preimage (continuous_add_const _)
  have hcov : (Set.univ : Set UnitAddCircle) ⊆ ⋃ S, V S := by
    intro x _
    obtain ⟨u, hu⟩ := hne
    have ho : IsOpen ((fun y => x + y) ⁻¹' U) := hU.preimage (continuous_const_add _)
    have hn : ((fun y => x + y) ⁻¹' U).Nonempty := ⟨u - x, by simpa using hu⟩
    obtain ⟨y, hyU, S, -, rfl⟩ := hd.inter_open_nonempty _ ho hn
    exact Set.mem_iUnion.2 ⟨S, hyU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo hcov
  refine ⟨(t.sup fun S => S.sup id) + 1, fun x => ?_⟩
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hx
  obtain ⟨S, hS, hxS⟩ := hx
  refine ⟨S, fun i hi => ?_, hxS⟩
  have h1 : i ≤ S.sup id := Finset.le_sup (f := id) hi
  have h2 : S.sup id ≤ t.sup fun S => S.sup id := Finset.le_sup (f := fun S => S.sup id) hS
  exact Finset.mem_range.2 (by omega)

/-- **At least `2^(L - J)` subsets of `range L` land in `U`.** -/
theorem count_ge {w : ℕ → UnitAddCircle} {U : Set UnitAddCircle} {J : ℕ}
    (hJ : ∀ x : UnitAddCircle, ∃ S ⊆ range J, x + ∑ i ∈ S, w i ∈ U) {L : ℕ} (hL : J ≤ L) :
    2 ^ (L - J) ≤ ((range L).powerset.filter fun T => ∑ i ∈ T, w i ∈ U).card := by
  choose S hSJ hSU using hJ
  set f : Finset ℕ → Finset ℕ := fun H => H ∪ S (∑ i ∈ H, w i)
  have hdisj : ∀ H ⊆ Ico J L, Disjoint H (S (∑ i ∈ H, w i)) := by
    intro H hH
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    have a := Finset.mem_Ico.1 (hH hi)
    have b := Finset.mem_range.1 (hSJ _ hi')
    omega
  have hcard : ((Ico J L).powerset).card = 2 ^ (L - J) := by
    rw [Finset.card_powerset, Nat.card_Ico]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro H hH
    have hH' : H ⊆ Ico J L := Finset.mem_powerset.1 hH
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Finset.mem_union.1 hi with h | h
      · have := Finset.mem_Ico.1 (hH' h); simp only [Finset.mem_range]; omega
      · have := Finset.mem_range.1 (hSJ _ h); simp only [Finset.mem_range]; omega
    · simp only [f]; rw [Finset.sum_union (hdisj H hH')]; exact hSU _
  · intro H1 hH1 H2 hH2 he
    have h1 : H1 ⊆ Ico J L := Finset.mem_powerset.1 hH1
    have h2 : H2 ⊆ Ico J L := Finset.mem_powerset.1 hH2
    -- `f H ∩ Ico J L = H`
    have key : ∀ H ⊆ Ico J L, f H ∩ Ico J L = H := by
      intro H hH
      ext i
      simp only [f, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hi⟩
        · exact h
        · have := Finset.mem_range.1 (hSJ _ h); have := Finset.mem_Ico.1 hi; omega
      · intro h; exact ⟨Or.inl h, hH h⟩
    rw [← key H1 h1, ← key H2 h2]
    exact congrArg (· ∩ Ico J L) he

/-- **Mass in `U`**: `c 2^(L - J) ≤ Σ_{T ⊆ range L} f (Σ_T w)`. -/
theorem mass_ge {w : ℕ → UnitAddCircle} {U : Set UnitAddCircle} {J : ℕ}
    (hJ : ∀ x : UnitAddCircle, ∃ S ⊆ range J, x + ∑ i ∈ S, w i ∈ U) {L : ℕ} (hL : J ≤ L)
    {f : UnitAddCircle → ℝ} (hf0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) (hfU : ∀ x ∈ U, c ≤ f x) :
    c * 2 ^ (L - J) ≤ ∑ T ∈ (range L).powerset, f (∑ i ∈ T, w i) := by
  set P := (range L).powerset
  set A := P.filter fun T => ∑ i ∈ T, w i ∈ U
  have hcnt : ((2 ^ (L - J) : ℕ) : ℝ) ≤ A.card := by exact_mod_cast count_ge hJ hL
  calc c * 2 ^ (L - J) = c * ((2 ^ (L - J) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ c * A.card := mul_le_mul_of_nonneg_left hcnt hc
    _ = ∑ T ∈ A, c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ T ∈ A, f (∑ i ∈ T, w i) := Finset.sum_le_sum fun T hT => hfU _ (Finset.mem_filter.1 hT).2
    _ ≤ ∑ T ∈ P, f (∑ i ∈ T, w i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ => hf0 _

/-- **Normalized**: `c / 2^J ≤ 2^(-L) Σ_{T ⊆ range L} f (Σ_T w)`. -/
theorem mean_ge {w : ℕ → UnitAddCircle} {U : Set UnitAddCircle} {J : ℕ}
    (hJ : ∀ x : UnitAddCircle, ∃ S ⊆ range J, x + ∑ i ∈ S, w i ∈ U) {L : ℕ} (hL : J ≤ L)
    {f : UnitAddCircle → ℝ} (hf0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) (hfU : ∀ x ∈ U, c ≤ f x) :
    c / 2 ^ J ≤ (2 ^ L)⁻¹ * ∑ T ∈ (range L).powerset, f (∑ i ∈ T, w i) := by
  have h := mass_ge hJ hL hf0 hc hfU
  have hsplit : (2 : ℝ) ^ L = 2 ^ (L - J) * 2 ^ J := by rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (L - J) := by positivity
  have hposJ : (0 : ℝ) < 2 ^ J := by positivity
  rw [div_le_iff₀ hposJ, hsplit, mul_inv, mul_assoc, mul_assoc]
  calc c = (2 ^ (L - J))⁻¹ * (c * 2 ^ (L - J)) := by field_simp
    _ ≤ (2 ^ (L - J))⁻¹ * ∑ T ∈ (range L).powerset, f (∑ i ∈ T, w i) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- **Every fixed open arc gets a positive proportion**: for every nonempty open `U` and every
`c ≥ 0`, one `J` (depending on `w`, `U` only) gives the normalized bound for all `L ≥ J` and all
`f ≥ 0` with `c ≤ f` on `U`. -/
theorem arc_mass {w : ℕ → UnitAddCircle} (hd : DenseSums w) {U : Set UnitAddCircle}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ℕ, ∀ L ≥ J, ∀ (f : UnitAddCircle → ℝ) (c : ℝ), (∀ x, 0 ≤ f x) → 0 ≤ c →
      (∀ x ∈ U, c ≤ f x) →
      c / 2 ^ J ≤ (2 ^ L)⁻¹ * ∑ T ∈ (range L).powerset, f (∑ i ∈ T, w i) := by
  obtain ⟨J, hJ⟩ := finite_cover hd hU hne
  exact ⟨J, fun L hL f c hf0 hc hfU => mean_ge hJ hL hf0 hc hfU⟩

/-! ## The base-4 specialization -/

/-- `4^j α` on the circle (definitionally `CantorSubsetRotation.weight`). -/
noncomputable def fourW (α : ℝ) (j : ℕ) : UnitAddCircle := (((4 : ℝ) ^ j * α : ℝ) : UnitAddCircle)

lemma sum_fourW (α : ℝ) (T : Finset ℕ) :
    ∑ i ∈ T, fourW α i = ((((∑ i ∈ T, 4 ^ i : ℕ) : ℝ) * α : ℝ) : UnitAddCircle) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, AddCircle.coe_add, fourW]

/-- **`F_T = Σ_{j ∈ T} 4^j`: a positive proportion of `F_T α` in every fixed open arc.** -/
theorem four_mean_ge {α : ℝ} (hd : DenseSums (fourW α)) {U : Set UnitAddCircle}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ℕ, ∀ L ≥ J, ∀ (f : UnitAddCircle → ℝ) (c : ℝ), (∀ x, 0 ≤ f x) → 0 ≤ c →
      (∀ x ∈ U, c ≤ f x) →
      c / 2 ^ J ≤ (2 ^ L)⁻¹ * ∑ T ∈ (range L).powerset,
        f ((((∑ i ∈ T, 4 ^ i : ℕ) : ℝ) * α : ℝ) : UnitAddCircle) := by
  obtain ⟨J, hJ⟩ := arc_mass hd hU hne
  refine ⟨J, fun L hL f c hf0 hc hfU => ?_⟩
  have := hJ L hL f c hf0 hc hfU
  simpa only [sum_fourW] using this

/-- **A periodic weight on the real line.**  For `f` `1`-periodic, `f ≥ 0`, `f ≥ c` on an open
interval `(a, b)`: one `J` gives `c 2^L / 2^J ≤ Σ_{T ⊆ range L} f (F_T α)` for all `L ≥ J`. -/
theorem periodic_mass {α : ℝ} (hd : DenseSums (fourW α)) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hf0 : ∀ x, 0 ≤ f x) {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (hfc : ∀ x ∈ Set.Ioo a b, c ≤ f x) :
    ∃ J : ℕ, ∀ L ≥ J, c / 2 ^ J * 2 ^ L ≤
      ∑ T ∈ (range L).powerset, f (((∑ i ∈ T, 4 ^ i : ℕ) : ℝ) * α) := by
  set g : UnitAddCircle → ℝ := hf.lift
  have hg : ∀ x : ℝ, g (x : UnitAddCircle) = f x := fun x => hf.lift_coe x
  set U : Set UnitAddCircle := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ioo a b
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : U.Nonempty := ⟨_, (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    induction p using QuotientAddGroup.induction_on with
    | H x => rw [show (QuotientAddGroup.mk x : UnitAddCircle) = (x : UnitAddCircle) from rfl, hg]
             exact hf0 x
  have hgU : ∀ p ∈ U, c ≤ g p := by
    rintro _ ⟨x, hx, rfl⟩; rw [hg]; exact hfc x hx
  obtain ⟨J, hJ⟩ := four_mean_ge hd hU hne
  refine ⟨J, fun L hL => ?_⟩
  have h := hJ L hL g c hg0 hc hgU
  simp only [hg] at h
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  calc c / 2 ^ J * 2 ^ L ≤ (2 ^ L)⁻¹ * (∑ T ∈ (range L).powerset,
        f (((∑ i ∈ T, 4 ^ i : ℕ) : ℝ) * α)) * 2 ^ L := mul_le_mul_of_nonneg_right h hpos.le
    _ = _ := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Guard: density is needed.  For `w = 0` (all sums `0`) and `U` an arc missing `0`, no subset
lands in `U`, so the count bound fails for every `J ≤ L`. -/
theorem count_guard : ¬ ∃ J : ℕ, ∀ x : UnitAddCircle,
    ∃ S ⊆ range J, x + ∑ _i ∈ S, (0 : UnitAddCircle) ∈ ({0}ᶜ : Set UnitAddCircle) := by
  rintro ⟨J, hJ⟩
  obtain ⟨S, -, hS⟩ := hJ 0
  simp at hS

end NormalNumbers.SqrtTwoRoutes.CantorArcMass

#print axioms NormalNumbers.SqrtTwoRoutes.CantorArcMass.arc_mass
#print axioms NormalNumbers.SqrtTwoRoutes.CantorArcMass.four_mean_ge
#print axioms NormalNumbers.SqrtTwoRoutes.CantorArcMass.count_ge
#print axioms NormalNumbers.SqrtTwoRoutes.CantorArcMass.periodic_mass
