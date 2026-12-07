/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.MissingWordMul
import NormalNumbers.BorelClass.SquareClassCount

/-!
# Square-class amplification with a finite missing-word witness

If `√D` misses a fixed word of length `k`, then all positive square multiples
`D m²`, `m ≤ M`, miss one common word of length
`k * 2^k * (Nat.log 2 ((M+1)^2) + 1)`. The word is chosen before the observation
horizon. This is a finite-count bridge, not an upper bound on that count.
-/

namespace NormalNumbers.BorelClass.FiniteWordSquareClass

open NormalNumbers SqrtTwoRoutes Finset
open MissingWordMul SquareClassCount

/-- Nonsquare radicands missing the specified word at every start below `N`. -/
noncomputable def missingRadicands (w : List ℕ) (X N : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun D => ¬ IsSquare D ∧
    ∀ n < N, ¬ OccursAt 2 (Real.sqrt D) w n

/-- A finite multiplier interval has a quadratic total carry budget. -/
theorem range_carry_budget (M : ℕ) :
    (∑ m ∈ range (M + 1), m) ≤ (M + 1) ^ 2 := by
  calc
    (∑ m ∈ range (M + 1), m) ≤ ∑ _ ∈ range (M + 1), (M + 1) :=
      sum_le_sum fun _ hm => (mem_range.mp hm).le
    _ = _ := by simp [pow_two]

/-- One fixed missing word in `√D` produces a common missing word in every
positive square multiple up to the selected multiplier cutoff. -/
@[blueprint (title := "Square-class amplification has a common finite missing-word witness")]
theorem square_class_common_missing {D : ℕ} (hD : ¬ IsSquare D)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hne : w ≠ [])
    (hmiss : ∀ n, ¬ OccursAt 2 (Real.sqrt D) w n) (M : ℕ) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧
      v.length = transferLength w.length ((M + 1) ^ 2) ∧
      ∀ N : ℕ, M ≤ (missingRadicands v (D * (M + 1) ^ 2) N).card := by
  classical
  obtain ⟨v, hv, hlen, h⟩ := exists_family_missing_word w hw hne
    (range (M + 1)) ((M + 1) ^ 2) (range_carry_budget M)
  refine ⟨v, hv, hlen, ?_⟩
  intro N
  have hD0 : 0 < D := Nat.pos_of_ne_zero (fun he => hD (he ▸ IsSquare.zero))
  have hmap : ∀ m ∈ range M,
      D * (m + 1) ^ 2 ∈ missingRadicands v (D * (M + 1) ^ 2) N := by
    intro m hm
    have hm' := mem_range.mp hm
    rw [missingRadicands, mem_filter, mem_range]
    refine ⟨Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by decide)) hD0, ?_, ?_⟩
    · apply irrational_sqrt_natCast_iff.mp
      rw [sqrt_mul_sq]
      exact (irrational_sqrt_natCast_iff.mpr hD).natCast_mul (by omega)
    · intro n _
      rw [sqrt_mul_sq]
      exact h (m + 1) (mem_range.mpr (by omega)) (by omega) (Real.sqrt D) n
        (fun _ _ => hmiss _)
  have hinj : ∀ m ∈ range M, ∀ n ∈ range M,
      D * (m + 1) ^ 2 = D * (n + 1) ^ 2 → m = n := by
    intro m _ n _ he
    have hs := Nat.eq_of_mul_eq_mul_left hD0 he
    nlinarith
  simpa using card_le_card_of_injOn (fun m => D * (m + 1) ^ 2) hmap hinj

/-- Open count input, with all quantifiers exposed. Believed as a
consequence of quadratic disjunctivity, not from a known counting mechanism.
The observation horizon may depend on `k`, `D`, and `M`, but not on the word. -/
def FiniteWordCountCriterion : Prop :=
  ∀ k : ℕ, 0 < k → ∀ D : ℕ, 0 < D → ∃ M : ℕ, 0 < M ∧ ∃ N : ℕ,
    ∀ v : List ℕ, (∀ d ∈ v, d < 2) →
      v.length = transferLength k ((M + 1) ^ 2) →
      (missingRadicands v (D * (M + 1) ^ 2) N).card < M

/-- The explicit finite word-count criterion suffices for every quadratic
irrational to be binary disjunctive. No count premise is discharged here. -/
@[blueprint (title := "Finite missing-word counts imply disjunctivity of all quadratic irrationals")]
theorem allQuadratic_of_finiteWordCount (hcount : FiniteWordCountCriterion) :
    AllQuadratic (IsDisjunctive 2) := by
  rw [allQuadratic_iff_sqrt (disjunctive_affineStable 2 le_rfl)]
  intro D hD
  rw [isDisjunctive_iff_forall_occursAt 2 le_rfl]
  intro w hw
  by_contra hno
  have hmiss : ∀ n, ¬ OccursAt 2 (Real.sqrt D) w n := by simpa using hno
  have hne : w ≠ [] := by
    rintro rfl
    exact hmiss 0 (by simp [OccursAt])
  have hD0 : 0 < D := Nat.pos_of_ne_zero (fun he => hD (he ▸ IsSquare.zero))
  obtain ⟨M, _, N, hN⟩ := hcount w.length (List.length_pos_iff.mpr hne) D hD0
  obtain ⟨v, hv, hlen, hlower⟩ := square_class_common_missing hD w hw hne hmiss M
  exact (not_lt_of_ge (hlower N)) (hN v hv hlen)

/-- For a finite radicand cutoff and one word length, disjunctivity supplies a
common finite horizon by taking the maximum of the finitely many first hits. -/
theorem exists_empty_missingRadicands
    (hall : ∀ D : ℕ, ¬ IsSquare D → IsDisjunctive 2 (Real.sqrt D)) (X L : ℕ) :
    ∃ N : ℕ, ∀ v : List ℕ, (∀ d ∈ v, d < 2) → v.length = L →
      missingRadicands v X N = ∅ := by
  classical
  have hit : ∀ p : Fin X × Fin (2 ^ L), ∃ n : ℕ,
      ¬ IsSquare p.1.val → OccursAt 2 (Real.sqrt p.1.val)
        (padWord 2 L p.2.val) n := by
    intro p
    by_cases hp : IsSquare p.1.val
    · exact ⟨0, fun h => (h hp).elim⟩
    · obtain ⟨n, hn⟩ := (isDisjunctive_iff_forall_occursAt 2 le_rfl _).mp
        (hall p.1.val hp) (padWord 2 L p.2.val) (padWord_digits_lt le_rfl _ _)
      exact ⟨n, fun _ => hn⟩
  choose first hfirst using hit
  refine ⟨univ.sup first + 1, ?_⟩
  intro v hv hlen
  apply eq_empty_iff_forall_notMem.mpr
  intro D hD
  obtain ⟨hDX, hns, hmiss⟩ := mem_filter.mp hD
  have hz : blockNatVal 2 v < 2 ^ L := by
    simpa only [hlen] using blockNatVal_lt 2 v hv
  let p : Fin X × Fin (2 ^ L) := (⟨D, mem_range.mp hDX⟩, ⟨blockNatVal 2 v, hz⟩)
  have he : padWord 2 L (blockNatVal 2 v) = v := by
    apply blockNatVal_inj 2 (by decide) _ _
      ((length_padWord le_rfl hz).trans hlen.symm) (padWord_digits_lt le_rfl _ _) hv
    exact blockNatVal_padWord le_rfl _ _
  have hh := hfirst p hns
  change OccursAt 2 (Real.sqrt D) (padWord 2 L (blockNatVal 2 v)) (first p) at hh
  rw [he] at hh
  exact hmiss (first p) (Nat.lt_succ_of_le (le_sup (mem_univ p))) hh

/-- The finite criterion is exactly as strong as quadratic disjunctivity. Its
value is the explicit logarithmic witness length; no easier premise is claimed. -/
@[blueprint (title := "The finite word-count criterion is equivalent to quadratic disjunctivity")]
theorem finiteWordCount_iff_allQuadratic :
    FiniteWordCountCriterion ↔ AllQuadratic (IsDisjunctive 2) := by
  refine ⟨allQuadratic_of_finiteWordCount, ?_⟩
  intro hall k _ D _
  obtain ⟨N, hN⟩ := exists_empty_missingRadicands
    ((allQuadratic_iff_sqrt (disjunctive_affineStable 2 le_rfl)).mp hall)
    (D * (1 + 1) ^ 2) (transferLength k ((1 + 1) ^ 2))
  refine ⟨1, by decide, N, ?_⟩
  intro v hv hlen
  rw [hN v hv hlen]
  simp

theorem allQuadHit_of_finiteWordCount (hcount : FiniteWordCountCriterion) :
    QuadTail.AllQuadHit := by
  intro a b c ha x hx _ _ hroot
  have hd := allQuadratic_of_finiteWordCount hcount a b c ha x hx hroot
  exact (isDisjunctive_iff_forall_occursAt 2 le_rfl x).mp hd [1, 1] (by simp)

/-- If the observation budget is smaller than the number of words, one word
misses every radicand. Such a short horizon cannot prove word-uniform scarcity. -/
@[blueprint (title := "The observation-budget obstruction for uniform missing-word counts")]
theorem short_horizon_control (X L N : ℕ) (hshort : X * N < 2 ^ L) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧ v.length = L ∧
      missingRadicands v X N = (range X).filter fun D => ¬ IsSquare D := by
  classical
  obtain ⟨v, hv, hlen, h⟩ := exists_common_missing_of_short (range X)
    (fun D : ℕ => Real.sqrt D) L N (by simpa using hshort)
  refine ⟨v, hv, hlen, ?_⟩
  ext D
  simp only [missingRadicands, mem_filter]
  exact ⟨fun hh => ⟨hh.1, hh.2.1⟩, fun hh => ⟨hh.1, hh.2, h D hh.1⟩⟩

/-- Any word-uniform estimate strong enough to beat a square class must pay
at least the full number of possible words in radicand-times-start observations. -/
@[blueprint (title := "A necessary observation budget for square-class word scarcity")]
theorem observation_budget_necessary {D : ℕ} (hD : ¬ IsSquare D) (M L N : ℕ)
    (hcount : ∀ v : List ℕ, (∀ d ∈ v, d < 2) → v.length = L →
      (missingRadicands v (D * (M + 1) ^ 2) N).card < M) :
    2 ^ L ≤ D * (M + 1) ^ 2 * N := by
  by_contra hshort
  obtain ⟨v, hv, hlen, he⟩ := short_horizon_control (D * (M + 1) ^ 2) L N (by omega)
  have hc := hcount v hv hlen
  rw [he] at hc
  have hs : AffineStable (fun _ : ℝ => False) := fun _ _ _ _ hf => hf.elim
  have hlower := square_class_lower hs hD (P := fun _ => False) (by simp) M
  simp only [badRadicands, not_false_eq_true, and_true] at hlower
  omega

/-- The logarithmic witness length still gives a polynomially large dictionary,
whose degree depends exponentially on the original missing-word length. -/
theorem transfer_dictionary_lower {k : ℕ} (hk : 0 < k) (B : ℕ) :
    B ^ (k * 2 ^ k) < 2 ^ transferLength k B := by
  calc
    B ^ (k * 2 ^ k) < (2 ^ (Nat.log 2 B + 1)) ^ (k * 2 ^ k) :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) B) (by positivity)
    _ = _ := by
      rw [← pow_mul]
      congr 1
      simp only [transferLength, transferBlocks]
      ring

/-- At the actual transferred word length the observation horizon must satisfy
`D*N > (M+1)^(2*(k*2^k-1))`. For an input word of length two the exponent is 14.
This rules out logarithmic-prefix sampling as a proof of this uniform criterion. -/
@[blueprint (title := "The transferred word-count criterion needs a long observation horizon")]
theorem transferred_horizon_lower {D : ℕ} (hD : ¬ IsSquare D) {k : ℕ} (hk : 0 < k)
    (M N : ℕ)
    (hcount : ∀ v : List ℕ, (∀ d ∈ v, d < 2) →
      v.length = transferLength k ((M + 1) ^ 2) →
      (missingRadicands v (D * (M + 1) ^ 2) N).card < M) :
    (M + 1) ^ (2 * (k * 2 ^ k - 1)) < D * N := by
  have h := (transfer_dictionary_lower hk ((M + 1) ^ 2)).trans_le
    (observation_budget_necessary hD M _ N hcount)
  have hkpos : 0 < k * 2 ^ k := Nat.mul_pos hk (by positivity)
  have he : ((M + 1) ^ 2) ^ (k * 2 ^ k) =
      ((M + 1) ^ 2) ^ (k * 2 ^ k - 1) * (M + 1) ^ 2 := by
    calc
      _ = ((M + 1) ^ 2) ^ ((k * 2 ^ k - 1) + 1) :=
        congrArg _ (Nat.sub_add_cancel (by omega : 1 ≤ k * 2 ^ k)).symm
      _ = _ := pow_succ _ _
  rw [he] at h
  have hh : ((M + 1) ^ 2) ^ (k * 2 ^ k - 1) * (M + 1) ^ 2 <
      (D * N) * (M + 1) ^ 2 := by simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hc := (Nat.mul_lt_mul_right (by positivity : 0 < (M + 1) ^ 2)).mp hh
  simpa only [pow_mul] using hc

end NormalNumbers.BorelClass.FiniteWordSquareClass
