/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistLongAlg
import NormalNumbers.ConjugateDrift.CollatzStammer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Architect

/-!
# The Subspace Theorem over `ℚ` as one cited Prop, transcribed from the published text

The twist lane cites the `p`-adic Subspace Theorem twice (`TwistStack.SchlickeweiTwoThree`,
rational forms in `m` variables; `TwistLongAlg.RidoutThree`, two variables with one algebraic
coefficient at `3`), and the conjugate-drift lane cites it once
(`ConjugateDrift.CollatzStammer.RidoutTwoThree`, two variables with one algebraic coefficient at
`2`).  Until this file each of the three was a transcription of its own, written from search
summaries.  Here the theorem is transcribed once, from a text that was read, and the three Props
are *derived* from it, so the transcription that has to be trusted is one statement.

## The source

M. Waldschmidt, *Words and transcendence*, in: Analytic Number Theory, Essays in Honour of Klaus
Roth, Cambridge University Press 2009, 449-470 (arXiv:0908.4034), Section 4.1, read from the
published text, 2026-12-06.  Verbatim:

> The theorems of Thue-Siegel-Roth and Ridout are very special cases of Schmidt's subspace
> theorem [60], established in 1972, together with its p-adic extension by Schlickewei in 1976.
> We state only a simplified version; see Bilu's Bourbaki lecture [27] for references and further
> recent achievements based on this fundamental result.
>
> For `x = (x_0, …, x_{m-1}) ∈ ℤ^m`, let `|x| = max{|x_0|, …, |x_{m-1}|}`.
>
> **Theorem 4.4 (Schmidt's subspace theorem).**  Let `m ⩾ 2` be an integer, `S` a finite set of
> places of `ℚ` containing the infinite place.  For each `v ∈ S`, let `L_{0,v}, …, L_{m-1,v}` be
> `m` independent linear forms in `m` variables with algebraic coefficients in the completion of
> `ℚ` at `v`.  Let `ε > 0`.  Then the set of `x = (x_0, …, x_{m-1}) ∈ ℤ^m` for which
> `∏_{v ∈ S} |L_{0,v}(x) ⋯ L_{m-1,v}(x)|_v ⩽ |x|^{-ε}`
> is contained in the union of finitely many proper subspaces of `ℚ^m`.

The same page derives Ridout's theorem from it with `S = {∞} ∪ {ℓ : ℓ ∣ g}` and computes
`∏_{ℓ ∣ g} |q|_ℓ = q^{-1}` for `q = g^k`, `g` squarefree, which fixes the normalization
`|ℓ|_ℓ = ℓ^{-1}` (Mathlib's `padicNorm` and the norm of `ℚ_[p]`).

## The transcription

`SubspaceTheoremQ` follows the text clause by clause:

* `S` is a finite set of primes (`Finset Nat.Primes`); the infinite place is always present.
* For each place the forms are the rows of an `m × m` matrix over the completion (`ℝ`, `ℚ_[p]`),
  linearly independent over that field, every coefficient algebraic over `ℚ`.
* The inequality is the non-strict one of the text, with the maximum norm (the norm of
  `Fin m → ℝ`).
* The conclusion "contained in the union of finitely many proper subspaces of `ℚ^m`" is stated
  with a finite set of nonzero rational covectors, one of which annihilates each solution.  A
  proper subspace lies in the kernel of a nonzero covector, so the two forms are equivalent.
* One deviation, on the weaker side: the Prop speaks of `x ≠ 0` only.  (`0` lies in every
  subspace; the text's statement with an empty family of subspaces is not excluded by it.)

What is *not* checked: Waldschmidt calls his statement "a simplified version" and refers to
Bilu's lecture for the references; neither Schmidt's nor Schlickewei's paper nor Bilu's text was
read.  The Prop is a transcription of a statement printed in a refereed survey by an expert, not
of the original theorem.

## The derived Props

* `subspace_two_three`: the case `S = {∞, 2, 3}` without dependent types.
* `schlickeweiTwoThree_of_subspace`, `ridoutThree_of_subspace`, `ridoutTwoThree_of_subspace`:
  **the three cited Props of the repo follow from `SubspaceTheoremQ`.**  In each the passage is
  the specialization the Prop's docstring claims: rational coefficients, strict inequality
  (`SchlickeweiTwoThree`, `RidoutThree`), an arbitrary finite index type, finitely many ratios
  instead of finitely many lines (`RidoutTwoThree`).
* `stack_le_of_subspace`, `longSites_share_le_of_subspace`,
  `algTwist_longSites_eq_empty_of_subspace`: three headlines of the lane restated on the one Prop.
* `not_subspaceConclusion_zero`: a control on the transcription.  With the zero forms the
  conclusion fails, so the independence clause cannot be dropped.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistSubspaceSource

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistRuns TwistStack TwistLongRuns
  TwistLongNat TwistLongRat TwistGap TwistLongAlg Filter

/-- A prime, as a place of `ℚ`. -/
local instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The conclusion of the Subspace Theorem for one system of forms and one `ε`: the nonzero
integer points `x` with `∏_{v} ∏_i |L_{i,v}(x)|_v ≤ ‖x‖^(-ε)` (`‖x‖` the maximum norm; the places
are `∞` and the primes of `S`) lie in finitely many proper rational subspaces: there is a finite
set `E` of nonzero rational covectors such that each such `x` is annihilated by one of them. -/
def SubspaceConclusion (m : ℕ) (S : Finset Nat.Primes) (Linf : Fin m → Fin m → ℝ)
    (L : ∀ p : Nat.Primes, Fin m → Fin m → ℚ_[(p : ℕ)]) (ε : ℝ) : Prop :=
  ∃ E : Finset (Fin m → ℚ), (∀ a ∈ E, a ≠ 0) ∧
    ∀ x : Fin m → ℤ, x ≠ 0 →
      (∏ i, |∑ l, Linf i l * (x l : ℝ)|) *
          (∏ p ∈ S, ∏ i, ‖∑ l, L p i l * (x l : ℚ_[(p : ℕ)])‖)
        ≤ ‖fun l => (x l : ℝ)‖ ^ (-ε) →
      ∃ a ∈ E, ∑ l, a l * (x l : ℚ) = 0

/-- **The Subspace Theorem over `ℚ` (Schmidt; `p`-adic extension by Schlickewei)**, as a
literature hypothesis (never asserted), transcribed from Waldschmidt, *Words and transcendence*
(2009), Theorem 4.4 (quoted in the module docstring).  `S` is a finite set of primes; the
infinite place is always there.  For `m ≥ 2` and, at each place, `m` linearly independent linear
forms in `m` variables with algebraic coefficients in the completion, and for every `ε > 0`, the
conclusion `SubspaceConclusion` holds: the nonzero integer points `x` with
`∏_{v} ∏_i |L_{i,v}(x)|_v ≤ ‖x‖^(-ε)` lie in finitely many proper rational subspaces. -/
@[blueprint (title := "The Subspace Theorem over Q (cited; Waldschmidt 2009, Theorem 4.4)")]
def SubspaceTheoremQ : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (S : Finset Nat.Primes)
    (Linf : Fin m → Fin m → ℝ) (L : ∀ p : Nat.Primes, Fin m → Fin m → ℚ_[(p : ℕ)]),
    LinearIndependent ℝ Linf → (∀ i l, IsAlgebraic ℚ (Linf i l)) →
    (∀ p ∈ S, LinearIndependent ℚ_[(p : ℕ)] (L p)) → (∀ p ∈ S, ∀ i l, IsAlgebraic ℚ (L p i l)) →
    ∀ ε : ℝ, 0 < ε → SubspaceConclusion m S Linf L ε

/-- **Control: the independence clause is load-bearing.**  For the zero forms (two variables, no
finite place) the left side of the inequality vanishes at every point, and the conclusion of the
theorem fails: no finite set of lines through the origin contains every nonzero point of `ℤ²`.
So `SubspaceTheoremQ` without `LinearIndependent ℝ Linf` would be false. -/
theorem not_subspaceConclusion_zero : ¬ SubspaceConclusion 2 ∅ 0 (fun _ => 0) 1 := by
  rintro ⟨E, hE0, hE⟩
  have hcov : ∀ t : ℕ, ∃ a ∈ E, a 0 + a 1 * (t : ℚ) = 0 := by
    intro t
    obtain ⟨a, ha, hl⟩ := hE ![1, (t : ℤ)] (by intro h; simpa using congrFun h 0) (by
      refine le_trans (le_of_eq ?_) (Real.rpow_nonneg (norm_nonneg _) _)
      simp)
    exact ⟨a, ha, by simpa [Fin.sum_univ_two] using hl⟩
  choose f hfE hf using hcov
  obtain ⟨s, t, hst, hfst⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => (⟨f t, hfE t⟩ : E))
  have h1 := hf s
  have h2 := hf t
  have hfeq : f s = f t := congrArg Subtype.val hfst
  rw [hfeq] at h1
  have ha1 : f t 1 = 0 := by
    have h3 : f t 1 * ((s:ℚ) - t) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exfalso
      apply hst
      have h4 : (s:ℚ) = t := by linarith
      exact_mod_cast h4
  have ha0 : f t 0 = 0 := by
    rw [ha1] at h2
    simpa using h2
  apply hE0 (f t) (hfE t)
  funext i
  fin_cases i
  · exact ha0
  · exact ha1

/-- The place `2`. -/
abbrev p2 : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The place `3`. -/
abbrev p3 : Nat.Primes := ⟨3, Nat.prime_three⟩

/-! ### The case `S = {∞, 2, 3}` -/

/-- `SubspaceTheoremQ` at `S = {∞, 2, 3}`, with the forms at `2` and `3` given over `ℚ_[2]` and
`ℚ_[3]` (no dependent family). -/
theorem subspace_two_three (h : SubspaceTheoremQ) {m : ℕ} (hm : 2 ≤ m)
    (Linf : Fin m → Fin m → ℝ) (L2 : Fin m → Fin m → ℚ_[2]) (L3 : Fin m → Fin m → ℚ_[3])
    (hinf : LinearIndependent ℝ Linf) (ainf : ∀ i l, IsAlgebraic ℚ (Linf i l))
    (h2 : LinearIndependent ℚ_[2] L2) (a2 : ∀ i l, IsAlgebraic ℚ (L2 i l))
    (h3 : LinearIndependent ℚ_[3] L3) (a3 : ∀ i l, IsAlgebraic ℚ (L3 i l))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (Fin m → ℚ), (∀ a ∈ E, a ≠ 0) ∧
      ∀ x : Fin m → ℤ, x ≠ 0 →
        (∏ i, |∑ l, Linf i l * (x l : ℝ)|) * (∏ i, ‖∑ l, L2 i l * (x l : ℚ_[2])‖) *
            (∏ i, ‖∑ l, L3 i l * (x l : ℚ_[3])‖) ≤ ‖fun l => (x l : ℝ)‖ ^ (-ε) →
        ∃ a ∈ E, ∑ l, a l * (x l : ℚ) = 0 := by
  classical
  have hne : p2 ≠ p3 := fun h => absurd (congrArg Subtype.val h) (by decide)
  let Lf : ∀ p : Nat.Primes, Fin m → Fin m → ℚ_[(p : ℕ)] := fun p =>
    if e2 : p = p2 then (by subst e2; exact L2)
    else if e3 : p = p3 then (by subst e3; exact L3) else 0
  have hLf2 : Lf p2 = L2 := by simp [Lf]
  have hLf3 : Lf p3 = L3 := by simp [Lf, hne.symm]
  obtain ⟨E, hE0, hE⟩ := h m hm {p2, p3} Linf Lf hinf ainf
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [hLf2]; exact h2
      · rw [Finset.mem_singleton] at hp
        subst hp
        rw [hLf3]; exact h3)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [hLf2]; exact a2
      · rw [Finset.mem_singleton] at hp
        subst hp
        rw [hLf3]; exact a3) ε hε
  refine ⟨E, hE0, fun x hx hle => hE x hx ?_⟩
  rw [Finset.prod_pair hne, hLf2, hLf3, ← mul_assoc]
  exact hle

/-! ### Rational forms: base change and reindexing -/

/-- Rows that are independent over `ℚ` stay independent over a field of characteristic zero. -/
theorem linearIndependent_ratCast {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Type*) [Field K]
    [CharZero K] {M : κ → κ → ℚ} (hM : LinearIndependent ℚ M) :
    LinearIndependent K (fun i l => ((M i l : ℚ) : K)) := by
  have h1 : IsUnit (Matrix.of M) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of M)).1 hM
  have h2 : IsUnit ((Rat.castHom K).mapMatrix (Matrix.of M)) := h1.map _
  exact (Matrix.linearIndependent_row_iff_isUnit
    (A := (Rat.castHom K).mapMatrix (Matrix.of M))).2 h2

/-- Independence of the rows of a square array does not depend on the names of the indices. -/
theorem linearIndependent_reindex {κ : Type*} {m : ℕ} (e : κ ≃ Fin m) {K : Type*} [Field K]
    {v : κ → κ → K} (hv : LinearIndependent K v) :
    LinearIndependent K (fun (i : Fin m) (l : Fin m) => v (e.symm i) (e.symm l)) := by
  have h1 : LinearIndependent K (fun i : κ => (LinearEquiv.funCongrLeft K K e.symm) (v i)) :=
    hv.map' (LinearEquiv.funCongrLeft K K e.symm).toLinearMap (LinearEquiv.ker _)
  exact (linearIndependent_equiv e.symm).2 h1

private theorem sum_reindex_cast {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (K : Type*)
    [DivisionRing K] [CharZero K] (M : κ → κ → ℚ) (y : κ → ℤ) (i : Fin m) :
    (∑ l : Fin m, ((M (e.symm i) (e.symm l) : ℚ) : K) * ((y (e.symm l) : ℤ) : K))
      = ((∑ l : κ, M (e.symm i) l * (y l : ℚ) : ℚ) : K) := by
  rw [Rat.cast_sum]
  refine Fintype.sum_equiv e.symm _ _ (fun l => ?_)
  simp

private theorem norm_reindex {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (y : κ → ℤ) :
    ‖fun l : Fin m => ((y (e.symm l) : ℤ) : ℝ)‖ = ‖fun l : κ => ((y l : ℤ) : ℝ)‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      norm_le_pi_norm (fun l : κ => ((y l : ℤ) : ℝ)) (e.symm i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    have := norm_le_pi_norm (fun l : Fin m => ((y (e.symm l) : ℤ) : ℝ)) (e k)
    simpa using this

/-- **`SchlickeweiTwoThree` is a case of the cited theorem**: rational forms at the three places
`∞, 2, 3`, the variables indexed by a finite type, the inequality strict. -/
@[blueprint (title := "The lane's rational Subspace Prop follows from the transcribed Theorem 4.4")]
theorem schlickeweiTwoThree_of_subspace (h : SubspaceTheoremQ) : SchlickeweiTwoThree := by
  classical
  intro κ _ hκ L₀ L₂ L₃ h0 h2 h3 ε hε
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨E, hE0, hE⟩ := subspace_two_three h hκ
    (fun i l => ((L₀ (e.symm i) (e.symm l) : ℚ) : ℝ))
    (fun i l => ((L₂ (e.symm i) (e.symm l) : ℚ) : ℚ_[2]))
    (fun i l => ((L₃ (e.symm i) (e.symm l) : ℚ) : ℚ_[3]))
    (linearIndependent_reindex e (linearIndependent_ratCast ℝ h0))
    (fun _ _ => isAlgebraic_ratCast ℚ _)
    (linearIndependent_reindex e (linearIndependent_ratCast ℚ_[2] h2))
    (fun _ _ => isAlgebraic_ratCast ℚ _)
    (linearIndependent_reindex e (linearIndependent_ratCast ℚ_[3] h3))
    (fun _ _ => isAlgebraic_ratCast ℚ _) hε
  refine ⟨E.image (fun a => a ∘ e), ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    intro h0'
    apply hE0 a' ha'
    funext i
    have := congrFun h0' (e.symm i)
    simpa using this
  · intro y hy hlt
    have hx : (fun l : Fin (Fintype.card κ) => y (e.symm l)) ≠ 0 := by
      intro h0'
      apply hy
      funext k
      have := congrFun h0' (e k)
      simpa using this
    have key : (∏ i, |∑ l, ((L₀ (e.symm i) (e.symm l) : ℚ) : ℝ) * ((y (e.symm l) : ℤ) : ℝ)|) *
        (∏ i, ‖∑ l, ((L₂ (e.symm i) (e.symm l) : ℚ) : ℚ_[2]) * ((y (e.symm l) : ℤ) : ℚ_[2])‖) *
        (∏ i, ‖∑ l, ((L₃ (e.symm i) (e.symm l) : ℚ) : ℚ_[3]) * ((y (e.symm l) : ℤ) : ℚ_[3])‖)
        = (((∏ i, |∑ l, L₀ i l * (y l : ℚ)|) * (∏ i, padicNorm 2 (∑ l, L₂ i l * (y l : ℚ))) *
              (∏ i, padicNorm 3 (∑ l, L₃ i l * (y l : ℚ))) : ℚ) : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_prod, Rat.cast_prod, Rat.cast_prod]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact Fintype.prod_equiv e.symm _ _ (fun i => by
          rw [sum_reindex_cast e ℝ L₀ y i, Rat.cast_abs])
      · exact Fintype.prod_equiv e.symm _ _ (fun i => by
          rw [sum_reindex_cast e ℚ_[2] L₂ y i, Padic.eq_padicNorm])
      · exact Fintype.prod_equiv e.symm _ _ (fun i => by
          rw [sum_reindex_cast e ℚ_[3] L₃ y i, Padic.eq_padicNorm])
    have hgoal : (∏ i, |∑ l, ((L₀ (e.symm i) (e.symm l) : ℚ) : ℝ) * ((y (e.symm l) : ℤ) : ℝ)|) *
        (∏ i, ‖∑ l, ((L₂ (e.symm i) (e.symm l) : ℚ) : ℚ_[2]) * ((y (e.symm l) : ℤ) : ℚ_[2])‖) *
        (∏ i, ‖∑ l, ((L₃ (e.symm i) (e.symm l) : ℚ) : ℚ_[3]) * ((y (e.symm l) : ℤ) : ℚ_[3])‖)
        ≤ ‖fun l : Fin (Fintype.card κ) => ((y (e.symm l) : ℤ) : ℝ)‖ ^ (-ε) := by
      rw [key, norm_reindex e y]
      exact hlt.le
    obtain ⟨a, ha, hline⟩ := hE (fun l => y (e.symm l)) hx hgoal
    refine ⟨a ∘ e, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    calc ∑ k, (a ∘ e) k * (y k : ℚ)
        = ∑ l, a l * ((y (e.symm l) : ℤ) : ℚ) := Fintype.sum_equiv e _ _ (fun k => by simp)
      _ = 0 := hline

/-! ### Two variables, one algebraic coefficient -/

theorem indep_id (K : Type*) [Field K] :
    LinearIndependent K (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → K) := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp at e0 e1
  exact ⟨e0, e1⟩

private theorem indep_alpha {K : Type*} [Field K] (α : K) :
    LinearIndependent K (![![α, -1], ![1, 0]] : Fin 2 → Fin 2 → K) := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp at e0 e1
  subst e1
  simp at e0
  exact ⟨rfl, e0⟩

theorem indep_alpha' {K : Type*} [Field K] (α : K) :
    LinearIndependent K (![![1, 0], ![α, -1]] : Fin 2 → Fin 2 → K) := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp at e0 e1
  subst e1
  simp at e0
  exact ⟨e0, rfl⟩

theorem alg_id (K : Type*) [Field K] [Algebra ℚ K] (i l : Fin 2) :
    IsAlgebraic ℚ ((![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → K) i l) := by
  fin_cases i <;> fin_cases l
  · exact isAlgebraic_one
  · exact isAlgebraic_zero
  · exact isAlgebraic_zero
  · exact isAlgebraic_one

theorem alg_neg_one (K : Type*) [Field K] [Algebra ℚ K] : IsAlgebraic ℚ (-1 : K) := by
  simpa using isAlgebraic_intCast (R := ℚ) (A := K) (-1)

private theorem alg_alpha {K : Type*} [Field K] [Algebra ℚ K] {α : K} (hα : IsAlgebraic ℚ α)
    (i l : Fin 2) : IsAlgebraic ℚ ((![![α, -1], ![1, 0]] : Fin 2 → Fin 2 → K) i l) := by
  fin_cases i <;> fin_cases l
  · exact hα
  · exact alg_neg_one K
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

theorem alg_alpha' {K : Type*} [Field K] [Algebra ℚ K] {α : K} (hα : IsAlgebraic ℚ α)
    (i l : Fin 2) : IsAlgebraic ℚ ((![![1, 0], ![α, -1]] : Fin 2 → Fin 2 → K) i l) := by
  fin_cases i <;> fin_cases l
  · exact isAlgebraic_one
  · exact isAlgebraic_zero
  · exact hα
  · exact alg_neg_one K

theorem vec_ne_zero {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : (![x, y] : Fin 2 → ℤ) ≠ 0 := by
  intro h
  rcases hxy with hx | hy
  · exact hx (by simpa using congrFun h 0)
  · exact hy (by simpa using congrFun h 1)

theorem vec_norm_le (x y : ℤ) :
    ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ≤ max |(x:ℝ)| |(y:ℝ)| := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  intro i
  fin_cases i
  · simp
  · simp

theorem vec_norm_pos {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ := by
  rw [norm_pos_iff]
  intro h
  apply vec_ne_zero hxy
  funext i
  have := congrFun h i
  simpa using this

theorem max_rpow_le {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (max |(x:ℝ)| |(y:ℝ)|) ^ (-ε) ≤ ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-ε) :=
  Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -ε ≤ 0)
    (Set.mem_Ioi.mpr (vec_norm_pos hxy))
    (Set.mem_Ioi.mpr (lt_of_lt_of_le (vec_norm_pos hxy) (vec_norm_le x y))) (vec_norm_le x y)

/-- **`RidoutThree` is a case of the cited theorem**: two variables, the forms `X, Y` at `∞` and
at `2`, and `αX - Y, X` at `3` with `α ∈ ℚ_3` algebraic; the inequality strict. -/
@[blueprint (title := "The lane's algebraic-coefficient Prop follows from the transcribed Theorem 4.4")]
theorem ridoutThree_of_subspace (h : SubspaceTheoremQ) : RidoutThree := by
  classical
  intro α hα ε hε
  obtain ⟨E', hE'0, hE'⟩ := subspace_two_three h (le_refl 2)
    (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[2])
    (![![α, -1], ![1, 0]] : Fin 2 → Fin 2 → ℚ_[3])
    (indep_id ℝ) (alg_id ℝ) (indep_id ℚ_[2]) (alg_id ℚ_[2]) (indep_alpha α) (alg_alpha hα) hε
  refine ⟨E'.image (fun a => (a 0, a 1)), ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    intro h0
    apply hE'0 a' ha'
    have h1 := (Prod.ext_iff.mp h0).1
    have h2 := (Prod.ext_iff.mp h0).2
    funext i
    fin_cases i
    · exact h1
    · exact h2
  · intro x y hxy hlt
    have hprod : (∏ i, |∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)|) *
        (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[2]) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℚ_[2])‖) *
        (∏ i, ‖∑ l, (![![α, -1], ![1, 0]] : Fin 2 → Fin 2 → ℚ_[3]) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℚ_[3])‖) =
        |(x:ℝ)| * |(y:ℝ)| * ((padicNorm 2 (x:ℚ) : ℚ) : ℝ) * ((padicNorm 2 (y:ℚ) : ℚ) : ℝ) *
          (‖α * (x : ℚ_[3]) - (y : ℚ_[3])‖ * ((padicNorm 3 (x:ℚ) : ℚ) : ℝ)) := by
      rw [← Padic.eq_padicNorm, ← Padic.eq_padicNorm, ← Padic.eq_padicNorm]
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, zero_add, neg_one_mul, ← sub_eq_add_neg, Rat.cast_intCast]
      ring
    have hgoal : (∏ i, |∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)|) *
        (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[2]) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℚ_[2])‖) *
        (∏ i, ‖∑ l, (![![α, -1], ![1, 0]] : Fin 2 → Fin 2 → ℚ_[3]) i l *
          (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℚ_[3])‖) ≤
        ‖fun l => (((![x, y] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-ε) := by
      rw [hprod]
      exact (hlt.trans_le (max_rpow_le hxy hε)).le
    obtain ⟨a, ha, hline⟩ := hE' ![x, y] (vec_ne_zero hxy) hgoal
    refine ⟨(a 0, a 1), Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    simpa [Fin.sum_univ_two] using hline

/-- **`RidoutTwoThree` (conjugate-drift lane) is a case of the cited theorem**: two variables,
the forms `Y₁, Y₂` at `∞` and at `3`, and `Y₁, xY₁ - Y₂` at `2` with `x` an algebraic 2-adic
integer.  Finitely many lines through the origin give finitely many ratios `Y₂ / Y₁`. -/
@[blueprint (title := "The conjugate-drift Ridout Prop follows from the transcribed Theorem 4.4")]
theorem ridoutTwoThree_of_subspace (h : SubspaceTheoremQ) :
    ConjugateDrift.CollatzStammer.RidoutTwoThree := by
  classical
  intro x hx ε hε
  have hxq : IsAlgebraic ℚ (x : ℚ_[2]) := by
    have h1 : IsAlgebraic ℤ (algebraMap ℤ_[2] ℚ_[2] x) := hx.algebraMap
    exact h1.extendScalars (RingHom.injective_int (algebraMap ℤ ℚ))
  obtain ⟨E, hE0, hE⟩ := subspace_two_three h (le_refl 2)
    (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ)
    (![![1, 0], ![(x : ℚ_[2]), -1]] : Fin 2 → Fin 2 → ℚ_[2])
    (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[3])
    (indep_id ℝ) (alg_id ℝ) (indep_alpha' _) (alg_alpha' hxq) (indep_id ℚ_[3]) (alg_id ℚ_[3]) hε
  refine ⟨E.image (fun a => -(a 0) / a 1), ?_⟩
  intro Y₁ Y₂ hY₁ hle
  have hxy : Y₁ ≠ 0 ∨ Y₂ ≠ 0 := Or.inl hY₁
  have hn : ‖x * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ = ‖(x : ℚ_[2]) * (Y₁ : ℚ_[2]) - (Y₂ : ℚ_[2])‖ := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast,
      PadicInt.coe_intCast]
  have hprod : (∏ i, |∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℝ)|) *
      (∏ i, ‖∑ l, (![![1, 0], ![(x : ℚ_[2]), -1]] : Fin 2 → Fin 2 → ℚ_[2]) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℚ_[2])‖) *
      (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[3]) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℚ_[3])‖) =
      |(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ) *
        (|(Y₂ : ℝ)| * ‖x * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ * (padicNorm 3 Y₂ : ℝ)) := by
    rw [hn, ← Padic.eq_padicNorm, ← Padic.eq_padicNorm, ← Padic.eq_padicNorm]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add, neg_one_mul, ← sub_eq_add_neg, Rat.cast_intCast]
    ring
  have hgoal : (∏ i, |∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℝ)|) *
      (∏ i, ‖∑ l, (![![1, 0], ![(x : ℚ_[2]), -1]] : Fin 2 → Fin 2 → ℚ_[2]) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℚ_[2])‖) *
      (∏ i, ‖∑ l, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ_[3]) i l *
        (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℚ_[3])‖) ≤
      ‖fun l => (((![Y₁, Y₂] : Fin 2 → ℤ) l : ℤ) : ℝ)‖ ^ (-ε) := by
    rw [hprod]
    exact hle.trans (max_rpow_le hxy hε)
  obtain ⟨a, ha, hline⟩ := hE ![Y₁, Y₂] (vec_ne_zero hxy) hgoal
  have hline' : a 0 * (Y₁ : ℚ) + a 1 * (Y₂ : ℚ) = 0 := by
    simpa [Fin.sum_univ_two] using hline
  have hY : (Y₁ : ℚ) ≠ 0 := by exact_mod_cast hY₁
  have ha1 : a 1 ≠ 0 := by
    intro h1
    rw [h1, zero_mul, add_zero] at hline'
    have h0 : a 0 = 0 := (mul_eq_zero.mp hline').resolve_right hY
    apply hE0 a ha
    funext i
    fin_cases i
    · exact h0
    · exact h1
  refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
  rw [div_eq_div_iff ha1 hY]
  linear_combination -hline'

/-! ### Headlines of the lane on the one cited Prop -/

/-- `TwistStack.stack_le` from the transcribed theorem: `k` stacked runs in one column are
together at most as long as one run can be, up to `ε log₂ B + O(1)`. -/
theorem stack_le_of_subspace (h : SubspaceTheoremQ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (j : ℕ) (x : ℕ → ℤ) (A t ℓ : ℕ → ℕ), IsStack k j x A t ℓ →
      ∀ B : ℝ, 1 ≤ B → (∀ i < k, |(x i : ℝ)| ≤ B) →
        (2:ℝ)^(∑ i ∈ Finset.range k, ℓ i) ≤ C * 3^j * B^ε :=
  stack_le (schlickeweiTwoThree_of_subspace h) k hε

/-- `TwistLongRuns.longSites_share_le` from the transcribed theorem: for every unit twist the long
runs hold a share at most `1/2 + ε` of the triangle. -/
theorem longSites_share_le_of_subspace (h : SubspaceTheoremQ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (c N r L : ℕ), ¬ 3 ∣ c → 1 ≤ r → N₀ ≤ N → δ * N ≤ L →
      ((longSites c N r L).card : ℝ) ≤ (1/2 + ε) * (sites 2 3 N Set.univ).card :=
  longSites_share_le (schlickeweiTwoThree_of_subspace h) hε hδ

/-- `TwistLongAlg.algTwist_longSites_eq_empty` from the transcribed theorem: an algebraic
irrational twist has no long runs from some row on. -/
theorem algTwist_longSites_eq_empty_of_subspace (h : SubspaceTheoremQ) {α : ℚ_[3]}
    (hα : IsAlgebraic ℚ α) (hirr : ∀ q : ℚ, (q : ℚ_[3]) ≠ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ c N r L : ℕ, N₀ ≤ N → ¬ 3 ∣ c → 1 ≤ r → δ * N ≤ L →
      ‖α - (c : ℚ_[3])‖ ≤ (3:ℝ)^(-(height N : ℤ)) → longSites c N r L = ∅ :=
  algTwist_longSites_eq_empty (ridoutThree_of_subspace h) hα hirr hδ

end NormalNumbers.ConjecturePoolDigits.TwistSubspaceSource
