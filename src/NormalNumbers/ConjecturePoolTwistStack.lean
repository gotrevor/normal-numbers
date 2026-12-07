/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finset.Sort
import Architect

/-!
# Stacked runs: the `p`-adic Subspace Theorem bounds any number of runs in one column

Arithmetic core of the multi-run ceiling of the twist lane (`ConjecturePoolTwistLongRuns` applies
it to the triangle).  Self-contained: no twist, no sites.

A *stack* of `k` runs in column `j` is a family of nonzero integers `x_0, …, x_{k-1}`, pairwise
congruent modulo `3^j`, with `|x_i| = 2^(t_i) A_i`, `2^(ℓ_i) A_i ≤ 3^j` and
`t_(i+1) + ℓ_i ≤ t_i`.  For runs of a unit twist `c` with anchors `A_i` at rows `n_0 < n_1 < …`
(`c 2^(n_i) ≡ ± A_i` modulo `3^j`) take `x_i = ± 2^(n_(k-1) - n_i) A_i`: all are `≡ c 2^(n_(k-1))`,
`ℓ_i` is the length of the run and `t_i - t_(i+1) = n_(i+1) - n_i ≥ ℓ_i` since runs are disjoint.

* `SchlickeweiTwoThree`: the cited theorem, as a hypothesis `Prop`.
* `stack_le`: **given the cited theorem, for every `k` and `ε > 0` there is `C` with
  `2^(ℓ_0 + … + ℓ_(k-1)) ≤ C 3^j B^ε`** for every stack with `|x_i| ≤ B`.  So `k` runs in one
  column are together at most as long as one run can be, up to `ε log₂ B + O(1)`, uniformly in
  the twist (the twist does not appear).

## Proof

Induction on the dimension of a rational subspace `W ⊆ ℚ^k` containing the stack `x`.  Write
`e_i` for the `i`-th coordinate restricted to `W`, and take the two greedy bases of the span of
the `e_i`: `P` (left greedy, `e_p` not in the span of the earlier ones) and `Q` (right greedy,
`e_q` not in the span of the later ones).  In the coordinates `y = (x_q)_(q ∈ Q)` apply the
Subspace Theorem with the forms

* at `∞`: `x_q`, `q ∈ Q`, of absolute value `2^(t_q) A_q`;
* at `2`: `x_p`, `p ∈ P`, of `2`-adic absolute value `≤ 2^(-t_p)`;
* at `3`: `x_q - x_(k-1)` for `q ∈ Q`, `q ≠ k-1`, of `3`-adic absolute value `≤ 3^(-j)`, and
  `x_(k-1)`.

Outside finitely many hyperplanes of `W` (which are subspaces of smaller dimension: induction)
`B^(-ε) ≤ ∏_Q 2^(t_q) A_q · 2^(-Σ_P t_p) · 3^(-(d-1)j)`, `d = #P = #Q`.  With
`2^(ℓ_q) A_q ≤ 3^j` this is `2^(Σ_Q ℓ_q + Σ_P t_p - Σ_Q t_q) ≤ 3^j B^ε`, and the exchange
inequality `Σ_Q t_q + Σ_(l ∉ Q) ℓ_l ≤ Σ_P t_p` (`abel_ineq`) finishes: it holds because
`#(P ∩ [0,i]) - #(Q ∩ [0,i]) = rank(e_0..e_i) + rank(e_(i+1)..e_(k-1)) - d ≥ 0`, with strict
inequality when `i ∉ Q` (then `e_i ≠ 0` lies in both spans: `rank_split`).  The case `d = 1`
(all coordinates proportional on `W`) is direct.

## The cited theorem

Schlickewei's `p`-adic Subspace Theorem (H. P. Schlickewei, *The 𝔭-adic Thue-Siegel-Roth-Schmidt
theorem*, Arch. Math. 29 (1977), 267-270), in the form of Bilu's survey *The many faces of the
Subspace Theorem* (Séminaire Bourbaki 967, arXiv:0907.2098), Theorem 2.3: for a finite set `S` of
primes including `∞` and, for each `p ∈ S`, linearly independent linear forms `L_(1,p), …,
L_(m,p)` in `m` variables with algebraic coefficients, the solutions `x ∈ ℤ^m` of
`∏_(p ∈ S) ∏_i |L_(i,p)(x)|_p ≤ ‖x‖^(-ε)` lie in finitely many proper subspaces of `ℚ^m`.
`SchlickeweiTwoThree` is the case `S = {∞, 2, 3}` with rational coefficients, `m ≥ 2`, strict
inequality (weaker), the variables indexed by an arbitrary finite type instead of `{1, …, m}`.
Transcription status (2026-12-06): Bilu's text was not read; the Prop is a *theorem* given
`TwistSubspaceSource.SubspaceTheoremQ`, which transcribes Waldschmidt 2009, Theorem 4.4, from the PDF.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistStack

open Submodule Module Finset

/-! ### The cited theorem -/

/-- **Schlickewei's `p`-adic Subspace Theorem for `S = {∞, 2, 3}`, rational forms**, as a
literature hypothesis (never asserted).  For `m = #κ ≥ 2` variables and three systems of `m`
linearly independent rational linear forms (`L₀` at `∞`, `L₂` at `2`, `L₃` at `3`), the nonzero
integer points `y` with
`∏_i |L₀ᵢ(y)| · ∏_i |L₂ᵢ(y)|₂ · ∏_i |L₃ᵢ(y)|₃ < ‖y‖^(-ε)` (`‖y‖` the maximum norm)
lie in finitely many proper rational subspaces: there is a finite set `E` of nonzero rational
covectors such that each such `y` is annihilated by one of them. -/
def SchlickeweiTwoThree : Prop :=
  ∀ (κ : Type) [Fintype κ], 2 ≤ Fintype.card κ →
    ∀ L₀ L₂ L₃ : κ → κ → ℚ,
      LinearIndependent ℚ L₀ → LinearIndependent ℚ L₂ → LinearIndependent ℚ L₃ →
      ∀ ε : ℝ, 0 < ε →
        ∃ E : Finset (κ → ℚ), (∀ a ∈ E, a ≠ 0) ∧
          ∀ y : κ → ℤ, y ≠ 0 →
            (((∏ i, |∑ l, L₀ i l * (y l : ℚ)|) * (∏ i, padicNorm 2 (∑ l, L₂ i l * (y l : ℚ))) *
              (∏ i, padicNorm 3 (∑ l, L₃ i l * (y l : ℚ))) : ℚ) : ℝ)
                < ‖fun l => (y l : ℝ)‖ ^ (-ε) →
            ∃ a ∈ E, ∑ l, a l * (y l : ℚ) = 0

/-! ### Greedy bases of a finite family of vectors -/

section Greedy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Left greedy: `v i` is not in the span of the earlier vectors. -/
def FreshL (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : ℕ → V) (i : ℕ) :
    Prop :=
  v i ∉ span K (v '' Set.Iio i)

/-- Right greedy (among the first `k` vectors): `v i` is not in the span of the later ones. -/
def FreshR (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : ℕ → V) (k i : ℕ) :
    Prop :=
  v i ∉ span K (v '' {m | i < m ∧ m < k})

theorem mem_span_freshL (v : ℕ → V) (n : ℕ) :
    ∀ i, i < n → v i ∈ span K (v '' {m | m < n ∧ FreshL K v m}) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hf : FreshL K v i
    · exact subset_span ⟨i, ⟨hi, hf⟩, rfl⟩
    · have h : v i ∈ span K (v '' Set.Iio i) := not_not.mp hf
      refine (span_le.mpr ?_) h
      rintro _ ⟨m, hm, rfl⟩
      exact ih m hm (lt_trans hm hi)

theorem mem_span_freshR (v : ℕ → V) (k n : ℕ) :
    ∀ e i, k = i + e + 1 → n ≤ i →
      v i ∈ span K (v '' {m | n ≤ m ∧ m < k ∧ FreshR K v k m}) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro i hk hn
    by_cases hf : FreshR K v k i
    · exact subset_span ⟨i, ⟨hn, by omega, hf⟩, rfl⟩
    · have h : v i ∈ span K (v '' {m | i < m ∧ m < k}) := not_not.mp hf
      refine (span_le.mpr ?_) h
      rintro _ ⟨m, ⟨hm1, hm2⟩, rfl⟩
      exact ih (k - m - 1) (by omega) m (by omega) (by omega)

theorem freshL_linearIndependent (v : ℕ → V) :
    LinearIndependent K (fun i : {i // FreshL K v i} => v i.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  have hT : (s.filter fun i => g i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_max_image _ (fun i : {i // FreshL K v i} => i.1) hT
  rw [Finset.mem_filter] at hm
  have hm2 : v m.1 ∉ span K (v '' Set.Iio m.1) := m.2
  apply hm2
  have h1 : g m • v m.1 = - ∑ i ∈ s.erase m, g i • v i.1 := by
    rw [← Finset.add_sum_erase s _ hm.1] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have h2 : v m.1 = (g m)⁻¹ • (- ∑ i ∈ s.erase m, g i • v i.1) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hm.2, one_smul]
  rw [h2]
  apply Submodule.smul_mem
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  by_cases hgi : g i = 0
  · rw [hgi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply subset_span
    refine ⟨i.1, ?_, rfl⟩
    have hle : i.1 ≤ m.1 :=
      hmax i (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, hgi⟩)
    have hne' : i.1 ≠ m.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
    exact lt_of_le_of_ne hle hne'

theorem freshR_linearIndependent (v : ℕ → V) (k : ℕ) :
    LinearIndependent K (fun i : {i // i < k ∧ FreshR K v k i} => v i.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  have hT : (s.filter fun i => g i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨m, hm, hmin⟩ :=
    Finset.exists_min_image _ (fun i : {i // i < k ∧ FreshR K v k i} => i.1) hT
  rw [Finset.mem_filter] at hm
  have hm2 : v m.1 ∉ span K (v '' {m' | m.1 < m' ∧ m' < k}) := m.2.2
  apply hm2
  have h1 : g m • v m.1 = - ∑ i ∈ s.erase m, g i • v i.1 := by
    rw [← Finset.add_sum_erase s _ hm.1] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have h2 : v m.1 = (g m)⁻¹ • (- ∑ i ∈ s.erase m, g i • v i.1) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hm.2, one_smul]
  rw [h2]
  apply Submodule.smul_mem
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  by_cases hgi : g i = 0
  · rw [hgi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply subset_span
    refine ⟨i.1, ⟨?_, i.2.1⟩, rfl⟩
    have hle : m.1 ≤ i.1 :=
      hmin i (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, hgi⟩)
    have hne' : i.1 ≠ m.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
    exact lt_of_le_of_ne hle (Ne.symm hne')

open Classical in
/-- The rank of the first `n` vectors is the number of left-greedy indices below `n`. -/
theorem finrank_span_Iio (v : ℕ → V) (n : ℕ) :
    finrank K (span K (v '' Set.Iio n)) = ((range n).filter (FreshL K v)).card := by
  set s := (range n).filter (FreshL K v) with hs
  have hLI : LinearIndependent K (fun i : s => v i.1) :=
    (freshL_linearIndependent (K := K) v).comp
      (fun i : s => (⟨i.1, (Finset.mem_filter.mp i.2).2⟩ : {i // FreshL K v i}))
      (fun a b h => Subtype.ext (congrArg (fun z : {i // FreshL K v i} => z.1) h))
  have hcard := finrank_span_eq_card hLI
  rw [Fintype.card_coe] at hcard
  rw [← hcard]
  have hset : Set.range (fun i : s => v i.1) = v '' {m | m < n ∧ FreshL K v m} := by
    ext w
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hi' := Finset.mem_filter.mp hi
      exact ⟨i, ⟨Finset.mem_range.mp hi'.1, hi'.2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2⟩⟩, rfl⟩
  have hspan : span K (v '' Set.Iio n) = span K (v '' {m | m < n ∧ FreshL K v m}) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact mem_span_freshL v n i hi
    · apply span_mono
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, hi.1, rfl⟩
  rw [hspan, hset]

open Classical in
/-- The rank of the vectors `n ≤ m < k` is the number of right-greedy indices among them. -/
theorem finrank_span_Ico (v : ℕ → V) (k n : ℕ) :
    finrank K (span K (v '' {m | n ≤ m ∧ m < k})) =
      ((Finset.Ico n k).filter (FreshR K v k)).card := by
  set s := (Finset.Ico n k).filter (FreshR K v k) with hs
  have hLI : LinearIndependent K (fun i : s => v i.1) :=
    (freshR_linearIndependent (K := K) v k).comp
      (fun i : s => (⟨i.1, (Finset.mem_Ico.mp (Finset.mem_filter.mp i.2).1).2,
        (Finset.mem_filter.mp i.2).2⟩ : {i // i < k ∧ FreshR K v k i}))
      (fun a b h => Subtype.ext (congrArg (fun z : {i // i < k ∧ FreshR K v k i} => z.1) h))
  have hcard := finrank_span_eq_card hLI
  rw [Fintype.card_coe] at hcard
  rw [← hcard]
  have hset : Set.range (fun i : s => v i.1) = v '' {m | n ≤ m ∧ m < k ∧ FreshR K v k m} := by
    ext w
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hi' := Finset.mem_filter.mp hi
      have hi'' := Finset.mem_Ico.mp hi'.1
      exact ⟨i, ⟨hi''.1, hi''.2, hi'.2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1, hi.2.1⟩, hi.2.2⟩⟩, rfl⟩
  have hspan : span K (v '' {m | n ≤ m ∧ m < k}) =
      span K (v '' {m | n ≤ m ∧ m < k ∧ FreshR K v k m}) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact mem_span_freshR v k n (k - i - 1) i (by omega) hi1
    · apply span_mono
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, ⟨hi.1, hi.2.1⟩, rfl⟩
  rw [hspan, hset]

open Classical in
/-- Cutting the family at `i`: the two ranks add up to at least the total rank, with one to
spare when `v i ≠ 0` is not right-greedy (it then lies in both spans). -/
theorem rank_split [FiniteDimensional K V] (v : ℕ → V) (k i : ℕ) (hi : i < k) (hv : v i ≠ 0) :
    finrank K (span K (v '' Set.Iio k)) + (if FreshR K v k i then 0 else 1) ≤
      finrank K (span K (v '' Set.Iio (i+1))) +
        finrank K (span K (v '' {m | i+1 ≤ m ∧ m < k})) := by
  have hU : span K (v '' Set.Iio (i+1)) ⊔ span K (v '' {m | i+1 ≤ m ∧ m < k}) =
      span K (v '' Set.Iio k) := by
    rw [← span_union, ← Set.image_union]
    congr 2
    ext m
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_ofPred_eq]
    omega
  have h := finrank_sup_add_finrank_inf_eq (span K (v '' Set.Iio (i+1)))
    (span K (v '' {m | i+1 ≤ m ∧ m < k}))
  rw [hU] at h
  split_ifs with hf
  · omega
  · have hmem : v i ∈ span K (v '' {m | i < m ∧ m < k}) := not_not.mp hf
    have hmem1 : v i ∈ span K (v '' Set.Iio (i+1)) :=
      subset_span ⟨i, Set.mem_Iio.mpr (Nat.lt_succ_self i), rfl⟩
    have hpos : 0 < finrank K
        ↥(span K (v '' Set.Iio (i+1)) ⊓ span K (v '' {m | i+1 ≤ m ∧ m < k})) := by
      rw [finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨v i, ⟨hmem1, hmem⟩⟩, ?_⟩
      intro h0
      exact hv (congrArg Subtype.val h0)
    omega

open Classical in
/-- The total rank, counted by the right-greedy indices. -/
theorem finrank_span_Iio_right (v : ℕ → V) (k : ℕ) :
    finrank K (span K (v '' Set.Iio k)) = ((range k).filter (FreshR K v k)).card := by
  have h := finrank_span_Ico (K := K) v k 0
  have hset : {m | 0 ≤ m ∧ m < k} = Set.Iio k := by
    ext m
    simp
  rw [hset] at h
  rw [h, Finset.range_eq_Ico]

open Classical in
/-- At every cut the left-greedy indices are ahead of the right-greedy ones, strictly when the cut
index is not right-greedy. -/
theorem count_ahead [FiniteDimensional K V] (v : ℕ → V) (k i : ℕ) (hi : i < k) (hv : v i ≠ 0) :
    (∑ m ∈ range (i+1), if FreshR K v k m then 1 else 0) + (if FreshR K v k i then 0 else 1)
      ≤ ∑ m ∈ range (i+1), if FreshL K v m then 1 else 0 := by
  have h1 := rank_split (K := K) v k i hi hv
  rw [finrank_span_Iio_right, finrank_span_Iio, finrank_span_Ico, Finset.card_filter,
    Finset.card_filter, Finset.card_filter] at h1
  have h2 := Finset.sum_range_add_sum_Ico (fun m => if FreshR K v k m then 1 else 0)
    (show i + 1 ≤ k by omega)
  omega

open Classical in
/-- Both greedy sets have the same number of elements (the rank). -/
theorem count_total (v : ℕ → V) (k : ℕ) :
    (∑ m ∈ range k, if FreshR K v k m then 1 else 0) =
      ∑ m ∈ range k, if FreshL K v m then 1 else 0 := by
  rw [← Finset.card_filter, ← Finset.card_filter, ← finrank_span_Iio_right, ← finrank_span_Iio]

end Greedy

/-! ### The exchange inequality -/

/-- **Exchange inequality** (summation by parts).  If the index set `P` is ahead of `Q` at every
cut, strictly at the cuts `i ∉ Q`, and `t` drops by at least `ℓ i` at each step, then
`Σ_Q t + Σ_(m < n, m ∉ Q) ℓ ≤ Σ_P t` up to the common boundary term. -/
theorem abel_ineq (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (t ℓ : ℕ → ℕ) (n : ℕ)
    (hstep : ∀ i < n, t (i+1) + ℓ i ≤ t i)
    (hcount : ∀ i < n, (∑ m ∈ range (i+1), if Q m then 1 else 0) + (if Q i then 0 else 1)
        ≤ ∑ m ∈ range (i+1), if P m then 1 else 0) :
    (∑ m ∈ range (n+1), if Q m then t m else 0) + (∑ m ∈ range n, if Q m then 0 else ℓ m)
      + (∑ m ∈ range (n+1), if P m then 1 else 0) * t n
      ≤ (∑ m ∈ range (n+1), if P m then t m else 0)
        + (∑ m ∈ range (n+1), if Q m then 1 else 0) * t n := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero]
    by_cases hP : P 0 <;> by_cases hQ : Q 0 <;> simp [hP, hQ]
  | succ n ih =>
    have ih' := ih (fun i hi => hstep i (by omega)) (fun i hi => hcount i (by omega))
    have hc := hcount n (by omega)
    have hs := hstep n (by omega)
    rw [Finset.sum_range_succ (fun m => if Q m then t m else 0) (n+1),
      Finset.sum_range_succ (fun m => if Q m then 0 else ℓ m) n,
      Finset.sum_range_succ (fun m => if P m then 1 else 0) (n+1),
      Finset.sum_range_succ (fun m => if P m then t m else 0) (n+1),
      Finset.sum_range_succ (fun m => if Q m then 1 else 0) (n+1)]
    generalize (∑ m ∈ range (n+1), if Q m then t m else 0) = SQ at ih' ⊢
    generalize (∑ m ∈ range n, if Q m then 0 else ℓ m) = L at ih' ⊢
    generalize (∑ m ∈ range (n+1), if P m then t m else 0) = SP at ih' ⊢
    generalize (∑ m ∈ range (n+1), if P m then 1 else 0) = a at ih' hc ⊢
    generalize (∑ m ∈ range (n+1), if Q m then 1 else 0) = b at ih' hc ⊢
    obtain ⟨e, rfl⟩ : ∃ e, a = b + e := ⟨a - b, by omega⟩
    have he : (if Q n then 0 else 1) ≤ e := by omega
    have h1 : SQ + L + e * t n ≤ SP := by nlinarith
    have h2 : e * (t (n+1) + ℓ n) ≤ e * t n := Nat.mul_le_mul_left e hs
    have h3 : (if Q n then 0 else ℓ n) ≤ e * ℓ n := by
      split_ifs at he ⊢ with hq
      · exact Nat.zero_le _
      · calc ℓ n = 1 * ℓ n := (one_mul _).symm
          _ ≤ e * ℓ n := Nat.mul_le_mul_right _ he
    have h4 : (if Q n then 0 else ℓ n) + e * t (n+1) ≤ e * t n := by
      have : e * (t (n+1) + ℓ n) = e * t (n+1) + e * ℓ n := by ring
      omega
    by_cases hP : P (n+1) <;> by_cases hQ : Q (n+1) <;> simp only [hP, hQ, ite_true, ite_false] <;>
      nlinarith

/-! ### Stacks -/

/-- A stack of `k` runs in column `j`: integers `x i`, pairwise congruent modulo `3^j`, with
`|x i| = 2^(t i) A i`, run lengths `ℓ i` with `2^(ℓ i) A i ≤ 3^j`, and `t` dropping by at least
`ℓ i` from `i` to `i + 1` (runs are disjoint). -/
structure IsStack (k j : ℕ) (x : ℕ → ℤ) (A t ℓ : ℕ → ℕ) : Prop where
  pos : ∀ i < k, 0 < A i
  abs : ∀ i < k, |x i| = 2^(t i) * (A i : ℤ)
  cong : ∀ i < k, ∀ i' < k, (3:ℤ)^j ∣ x i - x i'
  len : ∀ i < k, 2^(ℓ i) * A i ≤ 3^j
  gap : ∀ i, i + 1 < k → t (i+1) + ℓ i ≤ t i

/-- The `i`-th coordinate (`i < k`) as a linear form on a subspace of `ℚ^k`. -/
noncomputable def coordForm {k : ℕ} (W : Submodule ℚ (Fin k → ℚ)) (i : ℕ) : Module.Dual ℚ W :=
  if h : i < k then (LinearMap.proj (⟨i, h⟩ : Fin k)).domRestrict W else 0

theorem coordForm_apply {k : ℕ} (W : Submodule ℚ (Fin k → ℚ)) {i : ℕ} (h : i < k) (w : W) :
    coordForm W i w = (w : Fin k → ℚ) ⟨i, h⟩ := by
  unfold coordForm
  split
  · rfl
  · contradiction

/-- The real-number endgame: the product bound, the run lengths and the exchange inequality give
the stack bound. -/
theorem generic_arith {B ε : ℝ} (hB : 1 ≤ B) (j d TP TQ LQ Lc : ℕ) (PA : ℝ)
    (h1 : B^(-ε) ≤ ((2:ℝ)^TQ * PA) * ((2:ℝ)^TP)⁻¹ * (((3:ℝ)^j)^(d-1))⁻¹)
    (h2 : (2:ℝ)^LQ * PA ≤ ((3:ℝ)^j)^d) (hd : 1 ≤ d)
    (h3 : TQ + Lc ≤ TP) :
    (2:ℝ)^(LQ + Lc) ≤ 3^j * B^ε := by
  have hB0 : 0 < B := by linarith
  have hX : 0 < B^ε := Real.rpow_pos_of_pos hB0 ε
  rw [Real.rpow_neg hB0.le] at h1
  have h2P : (0:ℝ) < 2^TP := by positivity
  have h3P : (0:ℝ) < ((3:ℝ)^j)^(d-1) := by positivity
  -- clear the inverses
  have h1' : (2:ℝ)^TP * ((3:ℝ)^j)^(d-1) ≤ (2:ℝ)^TQ * PA * B^ε := by
    have h := mul_le_mul_of_nonneg_right h1
      (by positivity : (0:ℝ) ≤ B^ε * (2:ℝ)^TP * ((3:ℝ)^j)^(d-1))
    have e1 : (B^ε)⁻¹ * (B^ε * (2:ℝ)^TP * ((3:ℝ)^j)^(d-1)) = (2:ℝ)^TP * ((3:ℝ)^j)^(d-1) := by
      field_simp
    have e2 : ((2:ℝ)^TQ * PA) * ((2:ℝ)^TP)⁻¹ * (((3:ℝ)^j)^(d-1))⁻¹ *
        (B^ε * (2:ℝ)^TP * ((3:ℝ)^j)^(d-1)) = (2:ℝ)^TQ * PA * B^ε := by
      field_simp
    rw [e1, e2] at h
    exact h
  have h3' : (2:ℝ)^(TQ + Lc) ≤ 2^TP := pow_le_pow_right₀ (by norm_num) h3
  have hd' : ((3:ℝ)^j)^d = ((3:ℝ)^j)^(d-1) * 3^j := by
    rw [← pow_succ]
    congr 1
    omega
  have key : (2:ℝ)^(LQ + Lc) * ((2:ℝ)^TQ * ((3:ℝ)^j)^(d-1)) ≤
      (3^j * B^ε) * ((2:ℝ)^TQ * ((3:ℝ)^j)^(d-1)) := by
    calc (2:ℝ)^(LQ + Lc) * ((2:ℝ)^TQ * ((3:ℝ)^j)^(d-1))
        = (2:ℝ)^LQ * ((2:ℝ)^(TQ + Lc) * ((3:ℝ)^j)^(d-1)) := by ring
      _ ≤ (2:ℝ)^LQ * ((2:ℝ)^TP * ((3:ℝ)^j)^(d-1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h3' h3P.le
      _ ≤ (2:ℝ)^LQ * ((2:ℝ)^TQ * PA * B^ε) := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = (2:ℝ)^TQ * B^ε * ((2:ℝ)^LQ * PA) := by ring
      _ ≤ (2:ℝ)^TQ * B^ε * (((3:ℝ)^j)^(d-1) * 3^j) := by
          rw [← hd']
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (3^j * B^ε) * ((2:ℝ)^TQ * ((3:ℝ)^j)^(d-1)) := by ring
  exact le_of_mul_le_mul_right key (by positivity)

open Classical in
/-- **The exchange inequality for the two greedy bases.**  For nonzero vectors `v 0, …, v n` and
`t` dropping by at least `ℓ i` at each step, the left-greedy basis `P` and the right-greedy basis
`Q` satisfy `Σ_Q t + Σ_(m ∉ Q) ℓ ≤ Σ_P t`. -/
theorem exchange {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : ℕ → V) (n : ℕ) (hv : ∀ i ≤ n, v i ≠ 0) (t ℓ : ℕ → ℕ)
    (hstep : ∀ i < n, t (i+1) + ℓ i ≤ t i) :
    (∑ m ∈ range (n+1), if FreshR K v (n+1) m then t m else 0)
      + (∑ m ∈ range (n+1), if FreshR K v (n+1) m then 0 else ℓ m)
      ≤ ∑ m ∈ range (n+1), if FreshL K v m then t m else 0 := by
  have h := abel_ineq (FreshL K v) (FreshR K v (n+1)) t ℓ n hstep
    (fun i hi => count_ahead v (n+1) i (by omega) (hv i (by omega)))
  rw [count_total (K := K) v (n+1)] at h
  have hlast : FreshR K v (n+1) n := by
    unfold FreshR
    have hempty : {m | n < m ∧ m < n + 1} = (∅ : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, Set.image_empty, span_empty, Submodule.mem_bot]
    exact hv n le_rfl
  rw [Finset.sum_range_succ (fun m => if FreshR K v (n+1) m then 0 else ℓ m) n, if_pos hlast]
  omega

/-! ### The stack bound on a subspace -/

/-- The stack bound for the stacks lying in the rational subspace `W`. -/
def StackBound (k : ℕ) (ε : ℝ) (W : Submodule ℚ (Fin k → ℚ)) : Prop :=
  ∃ C : ℝ, ∀ (j : ℕ) (x : ℕ → ℤ) (A t ℓ : ℕ → ℕ), IsStack k j x A t ℓ →
    (fun i : Fin k => (x i : ℚ)) ∈ W → ∀ B : ℝ, 1 ≤ B → (∀ i < k, |(x i : ℝ)| ≤ B) →
      (2:ℝ)^(∑ i ∈ range k, ℓ i) ≤ C * 3^j * B^ε

theorem one_le_three_mul (j : ℕ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) : 1 ≤ (3:ℝ)^j * B^ε := by
  have h1 : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ B^ε := Real.one_le_rpow hB hε.le
  nlinarith

theorem tele_gap {k : ℕ} {t ℓ : ℕ → ℕ} (hgap : ∀ i, i + 1 < k → t (i+1) + ℓ i ≤ t i) :
    ∀ n, n < k → t n + ∑ m ∈ range n, ℓ m ≤ t 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hgap n hn
    rw [Finset.sum_range_succ]
    omega

theorem IsStack.abs_real {k j : ℕ} {x : ℕ → ℤ} {A t ℓ : ℕ → ℕ} (h : IsStack k j x A t ℓ) {i : ℕ}
    (hi : i < k) : |(x i : ℝ)| = 2^(t i) * (A i : ℝ) := by
  have := congrArg (Int.cast : ℤ → ℝ) (h.abs i hi)
  push_cast at this
  exact this

theorem IsStack.abs_rat {k j : ℕ} {x : ℕ → ℤ} {A t ℓ : ℕ → ℕ} (h : IsStack k j x A t ℓ) {i : ℕ}
    (hi : i < k) : |(x i : ℚ)| = 2^(t i) * (A i : ℚ) := by
  have := congrArg (Int.cast : ℤ → ℚ) (h.abs i hi)
  push_cast at this
  exact this

theorem IsStack.ne_zero {k j : ℕ} {x : ℕ → ℤ} {A t ℓ : ℕ → ℕ} (h : IsStack k j x A t ℓ) {i : ℕ}
    (hi : i < k) : x i ≠ 0 := by
  intro h0
  have h1 := h.abs i hi
  have h2 := h.pos i hi
  rw [h0, abs_zero] at h1
  have h3 : (0:ℤ) < 2^(t i) * (A i : ℤ) := by positivity
  omega

/-- The case of rank one: all coordinates are proportional on `W`. -/
theorem stackBound_of_proportional {n : ℕ} {ε : ℝ} (hε : 0 < ε) (W : Submodule ℚ (Fin (n+1) → ℚ))
    (ρ : ℚ) (hρ : ∀ w ∈ W, w ⟨0, Nat.succ_pos n⟩ = ρ * w ⟨n, Nat.lt_succ_self n⟩) :
    StackBound (n+1) ε W := by
  refine ⟨|(ρ : ℝ)|, ?_⟩
  intro j x A t ℓ hst hx B hB hxB
  have h0 := hst.abs_real (Nat.succ_pos n)
  have hn := hst.abs_real (Nat.lt_succ_self n)
  have hprop : (x 0 : ℝ) = (ρ : ℝ) * (x n : ℝ) := by
    have := hρ _ hx
    have h' : (x 0 : ℚ) = ρ * (x n : ℚ) := this
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h'
  have habs : (2:ℝ)^(t 0) * (A 0 : ℝ) = |(ρ : ℝ)| * ((2:ℝ)^(t n) * (A n : ℝ)) := by
    rw [← h0, ← hn, hprop, abs_mul]
  have htele := tele_gap hst.gap n (Nat.lt_succ_self n)
  have hA0 : (1:ℝ) ≤ (A 0 : ℝ) := by exact_mod_cast hst.pos 0 (Nat.succ_pos n)
  have hlen : (2:ℝ)^(ℓ n) * (A n : ℝ) ≤ 3^j := by exact_mod_cast hst.len n (Nat.lt_succ_self n)
  have h1 : (2:ℝ)^(t n) * (2:ℝ)^(∑ m ∈ range n, ℓ m) ≤ (2:ℝ)^(t 0) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) htele
  have h2 : (2:ℝ)^(t 0) ≤ (2:ℝ)^(t 0) * (A 0 : ℝ) := le_mul_of_one_le_right (by positivity) hA0
  have h3 : (2:ℝ)^(∑ m ∈ range n, ℓ m) ≤ |(ρ : ℝ)| * (A n : ℝ) := by
    have h4 : (2:ℝ)^(∑ m ∈ range n, ℓ m) * (2:ℝ)^(t n) ≤ (|(ρ : ℝ)| * (A n : ℝ)) * (2:ℝ)^(t n) := by
      calc (2:ℝ)^(∑ m ∈ range n, ℓ m) * (2:ℝ)^(t n) = (2:ℝ)^(t n) * (2:ℝ)^(∑ m ∈ range n, ℓ m) := by
            ring
        _ ≤ (2:ℝ)^(t 0) * (A 0 : ℝ) := h1.trans h2
        _ = (|(ρ : ℝ)| * (A n : ℝ)) * (2:ℝ)^(t n) := by rw [habs]; ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hBε : (1:ℝ) ≤ B^ε := Real.one_le_rpow hB hε.le
  rw [Finset.sum_range_succ, pow_add]
  calc (2:ℝ)^(∑ m ∈ range n, ℓ m) * (2:ℝ)^(ℓ n)
      ≤ (|(ρ : ℝ)| * (A n : ℝ)) * (2:ℝ)^(ℓ n) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = |(ρ : ℝ)| * ((2:ℝ)^(ℓ n) * (A n : ℝ)) := by ring
    _ ≤ |(ρ : ℝ)| * 3^j := mul_le_mul_of_nonneg_left hlen (abs_nonneg _)
    _ ≤ |(ρ : ℝ)| * 3^j * B^ε := le_mul_of_one_le_right (by positivity) hBε

theorem single_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ) (z : κ → ℚ) :
    ∑ l, (Pi.single q (1:ℚ) : κ → ℚ) l * z l = z q := by
  rw [Finset.sum_eq_single q]
  · rw [Pi.single_eq_same, one_mul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The forms at `3`: the differences to a base point, and the base point. -/
theorem diff_forms_linearIndependent {κ : Type*} [Fintype κ] [DecidableEq κ] (q0 : κ) :
    LinearIndependent ℚ (fun q : κ =>
      if q = q0 then (Pi.single q0 (1:ℚ) : κ → ℚ) else Pi.single q 1 - Pi.single q0 1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ q, q ≠ q0 → g q = 0 := by
    intro q' hq'
    have h := congrFun hg q'
    rw [Finset.sum_apply, Finset.sum_eq_single q'] at h
    · rw [if_neg hq'] at h
      simpa [Pi.single_eq_of_ne hq'] using h
    · intro q _ hq
      by_cases hq0 : q = q0
      · rw [if_pos hq0]
        simp [Pi.single_eq_of_ne hq']
      · rw [if_neg hq0]
        simp [Pi.single_eq_of_ne (Ne.symm hq), Pi.single_eq_of_ne hq']
    · intro h'
      exact absurd (Finset.mem_univ q') h'
  intro q
  by_cases hq : q = q0
  · subst hq
    have h := congrFun hg q
    rw [Finset.sum_apply, Finset.sum_eq_single q] at h
    · simpa using h
    · intro q' _ hq'
      rw [h1 q' hq', zero_smul]
      rfl
    · intro h'
      exact absurd (Finset.mem_univ q) h'
  · exact h1 q hq

theorem padicNorm_two_le {x : ℤ} {t : ℕ} (h : (2:ℤ)^t ∣ x) :
    padicNorm 2 (x : ℚ) ≤ ((2:ℚ)^t)⁻¹ := by
  have h' : ((2^t : ℕ) : ℤ) ∣ x := by
    push_cast
    exact h
  have h2 := (padicNorm.dvd_iff_norm_le (p := 2)).mp h'
  rw [zpow_neg, zpow_natCast] at h2
  exact_mod_cast h2

theorem padicNorm_three_le {x : ℤ} {t : ℕ} (h : (3:ℤ)^t ∣ x) :
    padicNorm 3 (x : ℚ) ≤ ((3:ℚ)^t)⁻¹ := by
  have h' : ((3^t : ℕ) : ℤ) ∣ x := by
    push_cast
    exact h
  have h2 := (padicNorm.dvd_iff_norm_le (p := 3)).mp h'
  rw [zpow_neg, zpow_natCast] at h2
  exact_mod_cast h2

/-- **The stack bound on every rational subspace**, by induction on the dimension. -/
theorem stackBound (hS : SchlickeweiTwoThree) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ D, ∀ W : Submodule ℚ (Fin (n+1) → ℚ), finrank ℚ W = D → StackBound (n+1) ε W := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro W hW
  classical
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → Module.Dual ℚ W, v = coordForm W := ⟨_, rfl⟩
  have hvapp : ∀ i (h : i < n+1) (w : W), v i w = (w : Fin (n+1) → ℚ) ⟨i, h⟩ := by
    intro i h w
    rw [hvdef]
    exact coordForm_apply W h w
  by_cases hz : ∀ i ≤ n, v i ≠ 0
  swap
  · -- some coordinate vanishes on `W`: no stack lies in `W`
    push Not at hz
    obtain ⟨i, hi, hvi⟩ := hz
    refine ⟨1, ?_⟩
    intro j x A t ℓ hst hx B hB hxB
    exfalso
    have h1 := hvapp i (by omega) ⟨_, hx⟩
    rw [hvi] at h1
    have h2 : (x i : ℚ) = 0 := h1.symm
    exact hst.ne_zero (show i < n+1 by omega) (by exact_mod_cast h2)
  set Ps : Finset ℕ := (range (n+1)).filter (FreshL ℚ v) with hPs
  set Qs : Finset ℕ := (range (n+1)).filter (FreshR ℚ v (n+1)) with hQs
  have hPQ : Qs.card = Ps.card := by
    rw [hPs, hQs, Finset.card_filter, Finset.card_filter]
    exact count_total v (n+1)
  have hltQ : ∀ q : Qs, q.1 < n+1 := fun q =>
    Finset.mem_range.mp (Finset.mem_filter.mp q.2).1
  have hltP : ∀ p : Ps, p.1 < n+1 := fun p =>
    Finset.mem_range.mp (Finset.mem_filter.mp p.2).1
  have hnQ : n ∈ Qs := by
    rw [hQs, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    unfold FreshR
    have hempty : {m | n < m ∧ m < n + 1} = (∅ : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, Set.image_empty, span_empty, Submodule.mem_bot]
    exact hz n le_rfl
  have hmemQ : ∀ i, i < n+1 → v i ∈ span ℚ (Set.range (fun q : Qs => v q.1)) := by
    intro i hi
    have h := mem_span_freshR (K := ℚ) v (n+1) 0 (n - i) i (by omega) (Nat.zero_le i)
    refine (span_mono ?_) h
    rintro _ ⟨m, ⟨-, hm, hf⟩, rfl⟩
    exact ⟨⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hf⟩⟩, rfl⟩
  have hLIQ : LinearIndependent ℚ (fun q : Qs => v q.1) :=
    (freshR_linearIndependent (K := ℚ) v (n+1)).comp
      (fun q : Qs => (⟨q.1, hltQ q, (Finset.mem_filter.mp q.2).2⟩ :
        {i // i < n+1 ∧ FreshR ℚ v (n+1) i}))
      (fun a b h => Subtype.ext
        (congrArg (fun z : {i // i < n+1 ∧ FreshR ℚ v (n+1) i} => z.1) h))
  have hLIP : LinearIndependent ℚ (fun p : Ps => v p.1) :=
    (freshL_linearIndependent (K := ℚ) v).comp
      (fun p : Ps => (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : {i // FreshL ℚ v i}))
      (fun a b h => Subtype.ext (congrArg (fun z : {i // FreshL ℚ v i} => z.1) h))
  by_cases hd2 : 2 ≤ Qs.card
  swap
  · -- rank one: every coordinate is a multiple of the last one
    have hQle : Qs.card ≤ 1 := by omega
    have h0 : v 0 ∈ span ℚ (Set.range (fun q : Qs => v q.1)) := hmemQ 0 (Nat.succ_pos n)
    have hsub : span ℚ (Set.range (fun q : Qs => v q.1)) ≤ span ℚ {v n} := by
      rw [span_le]
      rintro _ ⟨q, rfl⟩
      have hq : q.1 = n := (Finset.card_le_one.mp hQle) q.1 q.2 n hnQ
      show v q.1 ∈ (span ℚ {v n} : Set (Module.Dual ℚ W))
      rw [hq]
      exact subset_span (Set.mem_singleton _)
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.mp (hsub h0)
    apply stackBound_of_proportional hε W ρ
    intro w hw
    have h1 := hvapp 0 (Nat.succ_pos n) ⟨w, hw⟩
    have h2 := hvapp n (Nat.lt_succ_self n) ⟨w, hw⟩
    have h3 := congrArg (fun f : Module.Dual ℚ W => f ⟨w, hw⟩) hρ
    simp only [LinearMap.smul_apply, smul_eq_mul] at h3
    rw [h1, h2] at h3
    exact h3.symm
  -- the generic case: at least two independent coordinates
  have hcardκ : Fintype.card Qs = Qs.card := Fintype.card_coe Qs
  let φ : Qs ≃ Ps := Finset.equivOfCardEq hPQ
  let q0 : Qs := ⟨n, hnQ⟩
  have hΛex : ∀ p : Ps, ∃ c : Qs → ℚ, ∑ q, c q • v q.1 = v p.1 := fun p =>
    (mem_span_range_iff_exists_fun ℚ).mp (hmemQ p.1 (hltP p))
  choose Λ hΛ using hΛex
  let L₀ : Qs → Qs → ℚ := fun q => Pi.single q 1
  let L₂ : Qs → Qs → ℚ := fun q => Λ (φ q)
  let L₃ : Qs → Qs → ℚ := fun q =>
    if q = q0 then (Pi.single q0 (1:ℚ) : Qs → ℚ) else Pi.single q 1 - Pi.single q0 1
  have hL₀ : LinearIndependent ℚ L₀ := Pi.linearIndependent_single_one Qs ℚ
  have hL₃ : LinearIndependent ℚ L₃ := diff_forms_linearIndependent q0
  have hL₂ : LinearIndependent ℚ L₂ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have hcoef : ∀ q', ∑ q, g q * Λ (φ q) q' = 0 := by
      intro q'
      have h := congrFun hg q'
      rw [Finset.sum_apply] at h
      simpa [L₂] using h
    have h1 : ∑ q, g q • v (φ q).1 = 0 := by
      calc ∑ q, g q • v (φ q).1 = ∑ q, g q • ∑ q', Λ (φ q) q' • v q'.1 := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hΛ (φ q)]
        _ = ∑ q, ∑ q', (g q * Λ (φ q) q') • v q'.1 := by
            apply Finset.sum_congr rfl
            intro q _
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro q' _
            rw [smul_smul]
        _ = ∑ q', ∑ q, (g q * Λ (φ q) q') • v q'.1 := Finset.sum_comm
        _ = ∑ q', (∑ q, g q * Λ (φ q) q') • v q'.1 := by
            apply Finset.sum_congr rfl
            intro q' _
            rw [Finset.sum_smul]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro q' _
            rw [hcoef q', zero_smul]
    have hLIφ : LinearIndependent ℚ (fun q : Qs => v (φ q).1) := hLIP.comp φ φ.injective
    exact (Fintype.linearIndependent_iff.mp hLIφ) g h1 q
  obtain ⟨E, hE0, hE⟩ := hS Qs (by rw [hcardκ]; exact hd2) L₀ L₂ L₃ hL₀ hL₂ hL₃ ε hε
  -- the exceptional hyperplanes of `W`
  let fa : (Qs → ℚ) → ((Fin (n+1) → ℚ) →ₗ[ℚ] ℚ) := fun a =>
    ∑ q : Qs, a q • LinearMap.proj (⟨q.1, hltQ q⟩ : Fin (n+1))
  have hfa : ∀ (a : Qs → ℚ) (z : Fin (n+1) → ℚ), fa a z = ∑ q : Qs, a q * z ⟨q.1, hltQ q⟩ := by
    intro a z
    simp only [fa, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hWa : ∀ a ∈ E, finrank ℚ ↥(W ⊓ LinearMap.ker (fa a)) < D := by
    intro a ha
    rw [← hW]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hle : W ≤ LinearMap.ker (fa a) := by
      rw [← heq]
      exact inf_le_right
    have hzero : ∑ q : Qs, a q • v q.1 = 0 := by
      apply LinearMap.ext
      intro w
      have h1 : fa a (w : Fin (n+1) → ℚ) = 0 := LinearMap.mem_ker.mp (hle w.2)
      rw [hfa] at h1
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      rw [← h1]
      apply Finset.sum_congr rfl
      intro q _
      rw [LinearMap.smul_apply, smul_eq_mul, hvapp q.1 (hltQ q) w]
    exact hE0 a ha (funext fun q => Fintype.linearIndependent_iff.mp hLIQ a hzero q)
  have hCex : ∀ a : Qs → ℚ, ∃ C : ℝ, a ∈ E → ∀ (j : ℕ) (x : ℕ → ℤ) (A t ℓ : ℕ → ℕ),
      IsStack (n+1) j x A t ℓ → (fun i : Fin (n+1) => (x i : ℚ)) ∈ W ⊓ LinearMap.ker (fa a) →
      ∀ B : ℝ, 1 ≤ B → (∀ i < n+1, |(x i : ℝ)| ≤ B) →
        (2:ℝ)^(∑ i ∈ range (n+1), ℓ i) ≤ C * 3^j * B^ε := by
    intro a
    by_cases ha : a ∈ E
    · obtain ⟨C, hC⟩ := ih _ (hWa a ha) (W ⊓ LinearMap.ker (fa a)) rfl
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose Cf hCf using hCex
  refine ⟨1 + ∑ a ∈ E, |Cf a|, ?_⟩
  intro j x A t ℓ hst hx B hB hxB
  have hB0 : 0 < B := by linarith
  have hBε : 0 < B^ε := Real.rpow_pos_of_pos hB0 ε
  have h3j : (0:ℝ) < 3^j := by positivity
  by_cases hex : ∃ a ∈ E, ∑ l : Qs, a l * ((x l.1 : ℤ) : ℚ) = 0
  · -- the stack lies in an exceptional hyperplane: induction
    obtain ⟨a, ha, hay⟩ := hex
    have hxa : (fun i : Fin (n+1) => (x i : ℚ)) ∈ W ⊓ LinearMap.ker (fa a) := by
      refine ⟨hx, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hfa]
      exact hay
    have hb := hCf a ha j x A t ℓ hst hxa B hB hxB
    have hle : Cf a ≤ 1 + ∑ a ∈ E, |Cf a| := by
      have h1 : |Cf a| ≤ ∑ a ∈ E, |Cf a| :=
        Finset.single_le_sum (f := fun a => |Cf a|) (fun i _ => abs_nonneg _) ha
      have h2 := le_abs_self (Cf a)
      linarith
    calc (2:ℝ)^(∑ i ∈ range (n+1), ℓ i) ≤ Cf a * 3^j * B^ε := hb
      _ ≤ (1 + ∑ a ∈ E, |Cf a|) * 3^j * B^ε := by
          apply mul_le_mul_of_nonneg_right _ hBε.le
          exact mul_le_mul_of_nonneg_right hle h3j.le
  · -- the generic case: the product of the forms is at least `‖y‖^(-ε)`
    have hy0 : (fun l : Qs => x l.1) ≠ 0 := by
      intro h0
      exact hst.ne_zero (Nat.lt_succ_self n) (congrFun h0 q0)
    have hnot := not_lt.mp (fun hlt => hex (hE (fun l : Qs => x l.1) hy0 hlt))
    -- the values of the forms
    let w0 : W := ⟨fun i : Fin (n+1) => (x i : ℚ), hx⟩
    have hvx : ∀ i, i < n+1 → v i w0 = (x i : ℚ) := fun i hi => hvapp i hi w0
    have hV0 : ∀ q : Qs, ∑ l, L₀ q l * ((x l.1 : ℤ) : ℚ) = (x q.1 : ℚ) := fun q =>
      single_sum q (fun l : Qs => ((x l.1 : ℤ) : ℚ))
    have hV2 : ∀ q : Qs, ∑ l, L₂ q l * ((x l.1 : ℤ) : ℚ) = (x (φ q).1 : ℚ) := by
      intro q
      have h := congrArg (fun f : Module.Dual ℚ W => f w0) (hΛ (φ q))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
      rw [hvx _ (hltP (φ q))] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro l _
      rw [hvx _ (hltQ l)]
    have hV3 : ∀ q : Qs, ∑ l, L₃ q l * ((x l.1 : ℤ) : ℚ) =
        if q = q0 then (x n : ℚ) else (((x q.1 - x n : ℤ)) : ℚ) := by
      intro q
      by_cases hq : q = q0
      · simp only [L₃, if_pos hq]
        exact single_sum q0 (fun l : Qs => ((x l.1 : ℤ) : ℚ))
      · simp only [L₃, if_neg hq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [single_sum q (fun l : Qs => ((x l.1 : ℤ) : ℚ)),
          single_sum q0 (fun l : Qs => ((x l.1 : ℤ) : ℚ))]
        push_cast
        rfl
    simp only [hV0, hV2, hV3] at hnot
    -- the three products
    have hb0 : ∏ q : Qs, |(x q.1 : ℚ)| = ∏ q : Qs, ((2:ℚ)^(t q.1) * (A q.1 : ℚ)) :=
      Finset.prod_congr rfl (fun q _ => hst.abs_rat (hltQ q))
    have hb2 : ∏ q : Qs, padicNorm 2 (x (φ q).1 : ℚ) ≤ ((2:ℚ)^(∑ p : Ps, t p.1))⁻¹ := by
      rw [Equiv.prod_comp φ (fun p : Ps => padicNorm 2 (x p.1 : ℚ)), ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_inv_distrib]
      apply Finset.prod_le_prod₀
      · intro p _
        exact padicNorm.nonneg _
      · intro p _
        apply padicNorm_two_le
        have h := hst.abs p.1 (hltP p)
        have h2 : (2:ℤ)^(t p.1) ∣ |x p.1| := ⟨(A p.1 : ℤ), h⟩
        exact (dvd_abs _ _).mp h2
    have hb3 : ∏ q : Qs, padicNorm 3 (if q = q0 then (x n : ℚ) else (((x q.1 - x n : ℤ)) : ℚ))
        ≤ (((3:ℚ)^j)^(Qs.card - 1))⁻¹ := by
      calc ∏ q : Qs, padicNorm 3 (if q = q0 then (x n : ℚ) else (((x q.1 - x n : ℤ)) : ℚ))
          ≤ ∏ q : Qs, (if q = q0 then (1:ℚ) else ((3:ℚ)^j)⁻¹) := by
            apply Finset.prod_le_prod₀
            · intro q _
              exact padicNorm.nonneg _
            · intro q _
              by_cases hq : q = q0
              · rw [if_pos hq, if_pos hq]
                exact padicNorm.of_int _
              · rw [if_neg hq, if_neg hq]
                exact padicNorm_three_le (hst.cong q.1 (hltQ q) n (Nat.lt_succ_self n))
        _ = (((3:ℚ)^j)^(Qs.card - 1))⁻¹ := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0), if_pos rfl, one_mul,
              Finset.prod_congr rfl (fun q hq => if_neg (Finset.ne_of_mem_erase hq)),
              Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q0), Finset.card_univ,
              hcardκ, inv_pow]
    have hprodQ : (∏ q : Qs, |(x q.1 : ℚ)|) * (∏ q : Qs, padicNorm 2 (x (φ q).1 : ℚ)) *
        (∏ q : Qs, padicNorm 3 (if q = q0 then (x n : ℚ) else (((x q.1 - x n : ℤ)) : ℚ)))
        ≤ (∏ q : Qs, ((2:ℚ)^(t q.1) * (A q.1 : ℚ))) * ((2:ℚ)^(∑ p : Ps, t p.1))⁻¹ *
          (((3:ℚ)^j)^(Qs.card - 1))⁻¹ := by
      rw [hb0]
      apply mul_le_mul _ hb3 (Finset.prod_nonneg fun q _ => padicNorm.nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    have hprodR := (Rat.cast_le (K := ℝ)).mpr hprodQ
    have hnorm : ‖fun l : Qs => ((x l.1 : ℤ) : ℝ)‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB0.le]
      intro l
      rw [Real.norm_eq_abs]
      exact hxB l.1 (hltQ l)
    have hnpos : 0 < ‖fun l : Qs => ((x l.1 : ℤ) : ℝ)‖ := by
      rw [norm_pos_iff]
      intro h0
      have h1 : ((x n : ℤ) : ℝ) = 0 := congrFun h0 q0
      exact hst.ne_zero (Nat.lt_succ_self n) (by exact_mod_cast h1)
    have hBle : B^(-ε) ≤ ‖fun l : Qs => ((x l.1 : ℤ) : ℝ)‖^(-ε) :=
      Real.rpow_le_rpow_of_nonpos hnpos hnorm (by linarith)
    have h1 : B^(-ε) ≤ ((2:ℝ)^(∑ q : Qs, t q.1) * (∏ q : Qs, (A q.1 : ℝ))) *
        ((2:ℝ)^(∑ p : Ps, t p.1))⁻¹ * (((3:ℝ)^j)^(Qs.card - 1))⁻¹ := by
      have h := hBle.trans (hnot.trans hprodR)
      push_cast at h
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h
      exact h
    have h2 : (2:ℝ)^(∑ q : Qs, ℓ q.1) * (∏ q : Qs, (A q.1 : ℝ)) ≤ ((3:ℝ)^j)^Qs.card := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      calc ∏ q : Qs, ((2:ℝ)^(ℓ q.1) * (A q.1 : ℝ)) ≤ ∏ q : Qs, (3:ℝ)^j := by
            apply Finset.prod_le_prod₀
            · intro q _
              positivity
            · intro q _
              exact_mod_cast hst.len q.1 (hltQ q)
        _ = ((3:ℝ)^j)^Qs.card := by
            rw [Finset.prod_const, Finset.card_univ, hcardκ]
    -- the exchange inequality
    have hexch := exchange (K := ℚ) v n hz t ℓ (fun i hi => hst.gap i (by omega))
    have hTQ : ∑ q : Qs, t q.1 = ∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then t m else 0 := by
      rw [Finset.sum_coe_sort Qs t, hQs, Finset.sum_filter]
    have hTP : ∑ p : Ps, t p.1 = ∑ m ∈ range (n+1), if FreshL ℚ v m then t m else 0 := by
      rw [Finset.sum_coe_sort Ps t, hPs, Finset.sum_filter]
    have hLQ : ∑ q : Qs, ℓ q.1 = ∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then ℓ m else 0 := by
      rw [Finset.sum_coe_sort Qs ℓ, hQs, Finset.sum_filter]
    have hsplit : ∑ m ∈ range (n+1), ℓ m =
        (∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then ℓ m else 0) +
          ∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then 0 else ℓ m := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
    have h3 : (∑ q : Qs, t q.1) + (∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then 0 else ℓ m)
        ≤ ∑ p : Ps, t p.1 := by
      rw [hTQ, hTP]
      exact hexch
    have hfin := generic_arith hB j Qs.card _ _ _ _ _ h1 h2 (by omega) h3
    rw [hsplit, ← hLQ]
    calc (2:ℝ)^(∑ q : Qs, ℓ q.1 + ∑ m ∈ range (n+1), if FreshR ℚ v (n+1) m then 0 else ℓ m)
        ≤ 3^j * B^ε := hfin
      _ ≤ (1 + ∑ a ∈ E, |Cf a|) * (3^j * B^ε) := by
          apply le_mul_of_one_le_left (by positivity)
          have : 0 ≤ ∑ a ∈ E, |Cf a| := Finset.sum_nonneg fun a _ => abs_nonneg _
          linarith
      _ = (1 + ∑ a ∈ E, |Cf a|) * 3^j * B^ε := by ring

/-- **Stacked runs are no longer than one run** (given the cited Subspace Theorem).  For every
number `k` of runs and every `ε > 0` there is a constant `C` such that every stack of `k` runs in
any column `j`, with `|x i| ≤ B`, has `2^(ℓ 0 + … + ℓ (k-1)) ≤ C 3^j B^ε`.  The constant depends
only on `k` and `ε` (ineffectively), not on the twist, the column or the rows. -/
@[blueprint (title := "Stacked runs: k runs in one column are together at most as long as one, from the p-adic Subspace Theorem")]
theorem stack_le (hS : SchlickeweiTwoThree) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (j : ℕ) (x : ℕ → ℤ) (A t ℓ : ℕ → ℕ), IsStack k j x A t ℓ →
      ∀ B : ℝ, 1 ≤ B → (∀ i < k, |(x i : ℝ)| ≤ B) →
        (2:ℝ)^(∑ i ∈ range k, ℓ i) ≤ C * 3^j * B^ε := by
  rcases k with _ | n
  · refine ⟨1, ?_⟩
    intro j x A t ℓ _ B hB _
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    exact one_le_three_mul j hB hε
  · obtain ⟨C, hC⟩ := stackBound hS n hε _ ⊤ rfl
    exact ⟨C, fun j x A t ℓ hst B hB hxB => hC j x A t ℓ hst Submodule.mem_top B hB hxB⟩

/-- **Stacked runs, indexed by their anchor rows.**  The form used on the triangle: a finite set
`S` of at most `K` anchor rows `κ ≤ T`, with signed anchors `y κ` (`|y κ| = A κ`), all
`2^(T-κ) y κ` congruent modulo `3^j`, run lengths `ℓ κ` with `2^(ℓ κ) A κ ≤ 3^j`, and the runs
disjoint (`κ + ℓ κ ≤ κ'` for `κ < κ'`).  Then `2^(Σ_S ℓ) ≤ C 3^j B^ε`, with `C` depending only on
`K` and `ε`. -/
theorem stack_rows (hS : SchlickeweiTwoThree) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (j T : ℕ) (S : Finset ℕ) (y : ℕ → ℤ) (A ℓ : ℕ → ℕ), S.card ≤ K →
      (∀ κ ∈ S, κ ≤ T) → (∀ κ ∈ S, 0 < A κ) → (∀ κ ∈ S, |y κ| = (A κ : ℤ)) →
      (∀ κ ∈ S, ∀ κ' ∈ S, (3:ℤ)^j ∣ 2^(T-κ) * y κ - 2^(T-κ') * y κ') →
      (∀ κ ∈ S, 2^(ℓ κ) * A κ ≤ 3^j) →
      (∀ κ ∈ S, ∀ κ' ∈ S, κ < κ' → κ + ℓ κ ≤ κ') →
      ∀ B : ℝ, 1 ≤ B → (∀ κ ∈ S, (2:ℝ)^(T-κ) * (A κ : ℝ) ≤ B) →
        (2:ℝ)^(∑ κ ∈ S, ℓ κ) ≤ C * 3^j * B^ε := by
  have hk := fun k => stack_le hS k hε
  choose Cf hCf using hk
  refine ⟨∑ k ∈ range (K+1), |Cf k|, ?_⟩
  intro j T S y A ℓ hSK hT hA hy hcong hlen hgap B hB hBound
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨_, rfl⟩
  let e : Fin k ↪o ℕ := S.orderEmbOfFin hk
  let idx : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
  have hidx : ∀ i (h : i < k), idx i = e ⟨i, h⟩ := by
    intro i h
    simp only [idx, dif_pos h]
  have hmem : ∀ i, i < k → idx i ∈ S := by
    intro i h
    rw [hidx i h]
    exact Finset.orderEmbOfFin_mem S hk ⟨i, h⟩
  have hlt : ∀ i, i + 1 < k → idx i < idx (i+1) := by
    intro i h
    rw [hidx i (by omega), hidx (i+1) h]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  have hst : IsStack k j (fun i => 2^(T - idx i) * y (idx i)) (fun i => A (idx i))
      (fun i => T - idx i) (fun i => ℓ (idx i)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hA _ (hmem i hi)
    · intro i hi
      rw [abs_mul, abs_pow, abs_two, hy _ (hmem i hi)]
    · intro i hi i' hi'
      exact hcong _ (hmem i hi) _ (hmem i' hi')
    · intro i hi
      exact hlen _ (hmem i hi)
    · intro i hi
      have h1 := hgap _ (hmem i (by omega)) _ (hmem (i+1) hi) (hlt i hi)
      have h2 := hT _ (hmem (i+1) hi)
      show T - idx (i+1) + ℓ (idx i) ≤ T - idx i
      omega
  have hbnd : ∀ i < k, |(((2:ℤ)^(T - idx i) * y (idx i) : ℤ) : ℝ)| ≤ B := by
    intro i hi
    have h1 := hBound _ (hmem i hi)
    have h2 : |(((2:ℤ)^(T - idx i) * y (idx i) : ℤ) : ℝ)| = (2:ℝ)^(T - idx i) * (A (idx i) : ℝ) := by
      have h3 := congrArg (Int.cast : ℤ → ℝ) (hy _ (hmem i hi))
      push_cast at h3
      push_cast
      rw [abs_mul, abs_pow, abs_two, h3]
    rw [h2]
    exact h1
  have hmain := hCf k j _ _ _ _ hst B hB hbnd
  have hsum : ∑ i ∈ range k, ℓ (idx i) = ∑ κ ∈ S, ℓ κ := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ℓ (idx i)) k]
    have h1 : ∑ i : Fin k, ℓ (idx i) = ∑ i : Fin k, ℓ (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hidx i.1 i.2]
    rw [h1, ← Finset.map_orderEmbOfFin_univ S hk, Finset.sum_map]
    rfl
  rw [hsum] at hmain
  have hB0 : 0 < B := by linarith
  have hBε : 0 < B^ε := Real.rpow_pos_of_pos hB0 ε
  have h3j : (0:ℝ) < 3^j := by positivity
  have hle : Cf k ≤ ∑ k ∈ range (K+1), |Cf k| := by
    have h1 : |Cf k| ≤ ∑ k ∈ range (K+1), |Cf k| :=
      Finset.single_le_sum (f := fun k => |Cf k|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    exact (le_abs_self _).trans h1
  calc (2:ℝ)^(∑ κ ∈ S, ℓ κ) ≤ Cf k * 3^j * B^ε := hmain
    _ ≤ (∑ k ∈ range (K+1), |Cf k|) * 3^j * B^ε := by
        apply mul_le_mul_of_nonneg_right _ hBε.le
        exact mul_le_mul_of_nonneg_right hle h3j.le

end NormalNumbers.ConjecturePoolDigits.TwistStack
