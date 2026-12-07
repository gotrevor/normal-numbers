/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.FiniteWordSquareClass

/-!
# The admissible missing-word dictionary is still large

`MissingWordMul.familyCover` contains every output code that can arise from a
fixed missing input word and a finite multiplier family.  It is tempting to ask
for an exceptional-radicand estimate only for codes outside that cover.  This
module tests that replacement directly.

We add one extra group of `2^k` input blocks to the logarithmic transfer.  The
resulting complement of `familyCover` contains more than half of all output
codes.  Nevertheless every code in the complement is a valid common
missing-word witness, so the restricted count criterion still implies (and is
equivalent to) disjunctivity of every real quadratic irrational.  The same
polynomial observation-horizon obstruction survives with exactly the previous
exponent.  Thus restricting to the actual admissible codes, by itself, does not
remove the sampling barrier.

This does not rule out exploiting finer arithmetic structure inside the
minimal-length complement, nor does it prove any exceptional-count upper bound.
-/

namespace NormalNumbers.BorelClass.RestrictedWordSquareClass

open NormalNumbers SqrtTwoRoutes Finset
open MissingWordMul SquareClassCount FiniteWordSquareClass
open SqrtTwoRoutes.RecurrentComplexity

/-- One extra entropy group beyond `transferBlocks`.  The extra additive
constant is independent of the multiplier budget. -/
def paddedTransferBlocks (k B : ℕ) : ℕ :=
  2 ^ k * (Nat.log 2 B + 2)

/-- Length of a code built from `paddedTransferBlocks`. -/
def paddedTransferLength (k B : ℕ) : ℕ :=
  k * paddedTransferBlocks k B

/-- Output codes outside the actual finite carry cover. -/
def admissibleCodes (w : List ℕ) (S : Finset ℕ) (B : ℕ) : Finset ℕ :=
  range (2 ^ paddedTransferLength w.length B) \
    familyCover w S (paddedTransferBlocks w.length B)

/-- One extra entropy group makes the carry cover strictly smaller than half of
the full output dictionary. -/
theorem twice_carry_entropy_lt (b B : ℕ) (hb : 2 ≤ b) :
    2 * (B * (b - 1) ^ (b * (Nat.log 2 B + 2))) <
      b ^ (b * (Nat.log 2 B + 2)) := by
  let a := Nat.log 2 B + 1
  have hB : B < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) B
  have htwo : 2 * B < 2 ^ (a + 1) := by
    calc
      2 * B < 2 * 2 ^ a := Nat.mul_lt_mul_of_pos_left hB (by decide)
      _ = 2 ^ (a + 1) := by rw [pow_succ']; ring
  have hp : 0 < (b - 1) ^ (b * (a + 1)) := pow_pos (by omega) _
  have h := Nat.pow_le_pow_left (twice_pred_pow_le b hb) (a + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  have ha : Nat.log 2 B + 2 = a + 1 := by simp [a]
  rw [ha]
  calc
    2 * (B * (b - 1) ^ (b * (a + 1))) =
        (2 * B) * (b - 1) ^ (b * (a + 1)) := by simp [mul_assoc]
    _ < 2 ^ (a + 1) * (b - 1) ^ (b * (a + 1)) :=
      Nat.mul_lt_mul_of_pos_right htwo hp
    _ ≤ b ^ (b * (a + 1)) := h

/-- The finite-family carry cover occupies strictly less than half of the
padded dictionary. -/
theorem twice_familyCover_card_lt (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hne : w ≠ []) (S : Finset ℕ) (B : ℕ) (hB : ∑ m ∈ S, m ≤ B) :
    2 * (familyCover w S (paddedTransferBlocks w.length B)).card <
      2 ^ paddedTransferLength w.length B := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hne
  have hb : 2 ≤ 2 ^ w.length := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let t := paddedTransferBlocks w.length B
  have hc : (familyCover w S t).card ≤ B * (2 ^ w.length - 1) ^ t :=
    (familyCover_card w hw S t).trans (Nat.mul_le_mul_right _ hB)
  have h2 := Nat.mul_le_mul_left 2 hc
  exact h2.trans_lt (by
    simpa only [t, paddedTransferBlocks, paddedTransferLength, pow_mul] using
      twice_carry_entropy_lt (2 ^ w.length) B hb)

theorem carryCover_subset_range (w : List ℕ) (m t : ℕ) :
    carryCover w m t ⊆ range (2 ^ (w.length * t)) := by
  intro z hz
  obtain ⟨p, _, rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem familyCover_subset_range (w : List ℕ) (S : Finset ℕ) (t : ℕ) :
    familyCover w S t ⊆ range (2 ^ (w.length * t)) := by
  intro z hz
  obtain ⟨m, _, hzm⟩ := mem_biUnion.mp hz
  exact carryCover_subset_range w m t hzm

/-- More than half of all padded output codes are admissible witnesses.  This
is the content locator for the restricted-dictionary proposal. -/
@[blueprint (title := "The admissible carry-complement dictionary has density above one half")]
theorem total_lt_twice_admissibleCodes_card (w : List ℕ)
    (hw : ∀ d ∈ w, d < 2) (hne : w ≠ []) (S : Finset ℕ) (B : ℕ)
    (hB : ∑ m ∈ S, m ≤ B) :
    2 ^ paddedTransferLength w.length B < 2 * (admissibleCodes w S B).card := by
  let t := paddedTransferBlocks w.length B
  have hsub : familyCover w S t ⊆ range (2 ^ paddedTransferLength w.length B) := by
    simpa only [t, paddedTransferBlocks, paddedTransferLength] using
      familyCover_subset_range w S t
  have hsplit : (admissibleCodes w S B).card + (familyCover w S t).card =
      (range (2 ^ paddedTransferLength w.length B)).card := by
    simpa only [admissibleCodes, t, paddedTransferBlocks] using
      card_sdiff_add_card_eq_card hsub
  rw [card_range] at hsplit
  have hc : 2 * (familyCover w S t).card <
      2 ^ paddedTransferLength w.length B := by
    simpa only [t] using twice_familyCover_card_lt w hw hne S B hB
  omega

theorem admissibleCodes_nonempty (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hne : w ≠ []) (S : Finset ℕ) (B : ℕ) (hB : ∑ m ∈ S, m ≤ B) :
    (admissibleCodes w S B).Nonempty := by
  apply card_pos.mp
  have h := total_lt_twice_admissibleCodes_card w hw hne S B hB
  have hp : 0 < 2 ^ paddedTransferLength w.length B := by positivity
  omega

/-- Degenerate control: with no multipliers, every output code is admissible. -/
theorem admissibleCodes_empty_family (w : List ℕ) (B : ℕ) :
    admissibleCodes w ∅ B = range (2 ^ paddedTransferLength w.length B) := by
  simp [admissibleCodes, familyCover]

/-- Every code outside `familyCover` is a genuine common missing word for the
whole multiplier family. -/
theorem admissible_code_missing (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (S : Finset ℕ) (B z : ℕ) (hz : z ∈ admissibleCodes w S B)
    {m : ℕ} (hm : m ∈ S) (hm0 : 0 < m) (x : ℝ) (n : ℕ)
    (hmiss : ∀ i < paddedTransferBlocks w.length B,
      ¬ OccursAt 2 x w (n + w.length * i)) :
    ¬ OccursAt 2 ((m : ℝ) * x)
      (padWord 2 (paddedTransferLength w.length B) z) n := by
  have hz' := mem_sdiff.mp hz
  have hzlt := mem_range.mp hz'.1
  let v := padWord 2 (paddedTransferLength w.length B) z
  have hv : ∀ d ∈ v, d < 2 := padWord_digits_lt le_rfl _ _
  have hlen : v.length = paddedTransferLength w.length B :=
    length_padWord le_rfl hzlt
  intro hhit
  have he := (occursAt_iff_qk _ _ hv n).mp hhit
  rw [hlen, show blockNatVal 2 v = z from blockNatVal_padWord le_rfl _ _] at he
  apply hz'.2
  apply mem_biUnion.mpr
  refine ⟨m, hm, ?_⟩
  exact he ▸ qk_mul_mem_carryCover x w hw hm0
    (paddedTransferBlocks w.length B) n hmiss

/-- A square class supplies one admissible code whose word is missing from at
least `M` radicands, at every finite observation horizon. -/
@[blueprint (title := "Square-class amplification has an admissible carry-complement witness")]
theorem square_class_admissible_missing {D : ℕ} (hD : ¬ IsSquare D)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hne : w ≠ [])
    (hmiss : ∀ n, ¬ OccursAt 2 (Real.sqrt D) w n) (M : ℕ) :
    ∃ z ∈ admissibleCodes w (range (M + 1)) ((M + 1) ^ 2),
      ∀ N : ℕ, M ≤ (missingRadicands
        (padWord 2 (paddedTransferLength w.length ((M + 1) ^ 2)) z)
        (D * (M + 1) ^ 2) N).card := by
  classical
  obtain ⟨z, hz⟩ := admissibleCodes_nonempty w hw hne
    (range (M + 1)) ((M + 1) ^ 2) (range_carry_budget M)
  refine ⟨z, hz, ?_⟩
  intro N
  have hD0 : 0 < D := Nat.pos_of_ne_zero (fun he => hD (he ▸ IsSquare.zero))
  have hmap : ∀ m ∈ range M,
      D * (m + 1) ^ 2 ∈ missingRadicands
        (padWord 2 (paddedTransferLength w.length ((M + 1) ^ 2)) z)
        (D * (M + 1) ^ 2) N := by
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
      exact admissible_code_missing w hw (range (M + 1)) ((M + 1) ^ 2) z hz
        (mem_range.mpr (by omega)) (by omega) (Real.sqrt D) n
        (fun _ _ => hmiss _)
  have hinj : ∀ m ∈ range M, ∀ n ∈ range M,
      D * (m + 1) ^ 2 = D * (n + 1) ^ 2 → m = n := by
    intro m _ n _ he
    have hs := Nat.eq_of_mul_eq_mul_left hD0 he
    nlinarith
  simpa using card_le_card_of_injOn (fun m => D * (m + 1) ^ 2) hmap hinj

/-- The proposed restricted count input.  Only words whose codes lie outside
the actual finite carry cover are counted. -/
def AdmissibleWordCountCriterion : Prop :=
  ∀ k : ℕ, 0 < k → ∀ D : ℕ, 0 < D → ∃ M : ℕ, 0 < M ∧ ∃ N : ℕ,
    ∀ w : List ℕ, (∀ d ∈ w, d < 2) → w.length = k →
      ∀ z ∈ admissibleCodes w (range (M + 1)) ((M + 1) ^ 2),
        (missingRadicands
          (padWord 2 (paddedTransferLength k ((M + 1) ^ 2)) z)
          (D * (M + 1) ^ 2) N).card < M

/-- The restricted count still implies disjunctivity of every real quadratic
irrational. -/
theorem allQuadratic_of_admissibleWordCount
    (hcount : AdmissibleWordCountCriterion) :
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
  obtain ⟨z, hz, hlower⟩ := square_class_admissible_missing hD w hw hne hmiss M
  exact (not_lt_of_ge (hlower N)) (hN w hw rfl z hz)

/-- The admissible-code restriction is still exactly as strong as quadratic
disjunctivity.  It is a potentially different analytic formulation, not a
weaker mathematical target. -/
@[blueprint (title := "Admissible carry-complement counts are equivalent to quadratic disjunctivity")]
theorem admissibleWordCount_iff_allQuadratic :
    AdmissibleWordCountCriterion ↔ AllQuadratic (IsDisjunctive 2) := by
  refine ⟨allQuadratic_of_admissibleWordCount, ?_⟩
  intro hall k _ D _
  obtain ⟨N, hN⟩ := exists_empty_missingRadicands
    ((allQuadratic_iff_sqrt (disjunctive_affineStable 2 le_rfl)).mp hall)
    (D * (1 + 1) ^ 2) (paddedTransferLength k ((1 + 1) ^ 2))
  refine ⟨1, by decide, N, ?_⟩
  intro w hw hlen z hz
  have hzlt : z < 2 ^ paddedTransferLength w.length ((1 + 1) ^ 2) :=
    mem_range.mp (mem_sdiff.mp hz).1
  have hv := padWord_digits_lt le_rfl
    (paddedTransferLength w.length ((1 + 1) ^ 2)) z
  have hvlen : (padWord 2 (paddedTransferLength k ((1 + 1) ^ 2)) z).length =
      paddedTransferLength k ((1 + 1) ^ 2) := by
    rw [show paddedTransferLength k ((1 + 1) ^ 2) =
        paddedTransferLength w.length ((1 + 1) ^ 2) by rw [hlen]]
    exact length_padWord le_rfl hzlt
  rw [hN _ (by simpa [hlen] using hv) hvlen]
  simp

/-- A short observation window misses an admissible code, not merely an
arbitrary code.  The half-density theorem is the only extra input. -/
theorem exists_admissible_common_missing_of_short {α : Type*}
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hne : w ≠ [])
    (S : Finset ℕ) (B : ℕ) (hB : ∑ m ∈ S, m ≤ B)
    (A : Finset α) (x : α → ℝ) (N : ℕ)
    (hshort : 2 * (A.card * N) < 2 ^ paddedTransferLength w.length B) :
    ∃ z ∈ admissibleCodes w S B, ∀ a ∈ A, ∀ n < N,
      ¬ OccursAt 2 (x a)
        (padWord 2 (paddedTransferLength w.length B) z) n := by
  classical
  let seen := (A ×ˢ range N).image fun p => qk (x p.1)
    (paddedTransferLength w.length B) p.2
  have hseen : seen.card ≤ A.card * N := by
    calc
      seen.card ≤ (A ×ˢ range N).card := card_image_le
      _ = A.card * N := by simp
  have hlarge := total_lt_twice_admissibleCodes_card w hw hne S B hB
  have hcard : seen.card < (admissibleCodes w S B).card := by
    omega
  obtain ⟨z, hz, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨z, hz, ?_⟩
  have hzlt := mem_range.mp (mem_sdiff.mp hz).1
  let v := padWord 2 (paddedTransferLength w.length B) z
  have hv : ∀ d ∈ v, d < 2 := padWord_digits_lt le_rfl _ _
  have hlen : v.length = paddedTransferLength w.length B :=
    length_padWord le_rfl hzlt
  intro a ha n hn hhit
  have he := (occursAt_iff_qk _ _ hv n).mp hhit
  rw [hlen, show blockNatVal 2 v = z from blockNatVal_padWord le_rfl _ _] at he
  apply hnot
  exact mem_image.mpr ⟨(a, n), mem_product.mpr ⟨ha, mem_range.mpr hn⟩, he⟩

/-- Even after restricting to admissible codes, a word-uniform estimate beating
one square class must observe at least half of the padded dictionary. -/
@[blueprint (title := "Admissible witness codes retain the observation-budget obstruction")]
theorem admissible_observation_budget_necessary {D : ℕ} (hD : ¬ IsSquare D)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hne : w ≠ []) (M N : ℕ)
    (hcount : ∀ z ∈ admissibleCodes w (range (M + 1)) ((M + 1) ^ 2),
      (missingRadicands
        (padWord 2 (paddedTransferLength w.length ((M + 1) ^ 2)) z)
        (D * (M + 1) ^ 2) N).card < M) :
    2 ^ paddedTransferLength w.length ((M + 1) ^ 2) ≤
      2 * (D * (M + 1) ^ 2 * N) := by
  by_contra hshort
  obtain ⟨z, hz, hmiss⟩ := exists_admissible_common_missing_of_short
    w hw hne (range (M + 1)) ((M + 1) ^ 2) (range_carry_budget M)
    (range (D * (M + 1) ^ 2)) (fun d : ℕ => Real.sqrt d) N (by
      simp only [card_range]
      omega)
  have he : missingRadicands
      (padWord 2 (paddedTransferLength w.length ((M + 1) ^ 2)) z)
      (D * (M + 1) ^ 2) N =
      (range (D * (M + 1) ^ 2)).filter fun d => ¬ IsSquare d := by
    ext d
    simp only [missingRadicands, mem_filter]
    exact ⟨fun hh => ⟨hh.1, hh.2.1⟩,
      fun hh => ⟨hh.1, hh.2, hmiss d hh.1⟩⟩
  have hc := hcount z hz
  rw [he] at hc
  have hs : AffineStable (fun _ : ℝ => False) := fun _ _ _ _ hf => hf.elim
  have hlower := square_class_lower hs hD (P := fun _ => False) (by simp) M
  simp only [badRadicands, not_false_eq_true, and_true] at hlower
  omega

/-- The padded dictionary is more than twice as large as the polynomial lower
bound for the original logarithmic transfer. -/
theorem twice_transfer_dictionary_lower {k : ℕ} (hk : 0 < k) (B : ℕ) :
    2 * B ^ (k * 2 ^ k) < 2 ^ paddedTransferLength k B := by
  have h := Nat.mul_lt_mul_of_pos_left (transfer_dictionary_lower hk B)
    (by decide : 0 < 2)
  have hgap : transferLength k B + 1 ≤ paddedTransferLength k B := by
    have he : paddedTransferLength k B = transferLength k B + k * 2 ^ k := by
      simp only [paddedTransferLength, paddedTransferBlocks, transferLength, transferBlocks]
      ring
    rw [he]
    have : 0 < k * 2 ^ k := Nat.mul_pos hk (by positivity)
    omega
  calc
    2 * B ^ (k * 2 ^ k) < 2 * 2 ^ transferLength k B := h
    _ = 2 ^ (transferLength k B + 1) := by rw [pow_succ']
    _ ≤ 2 ^ paddedTransferLength k B := Nat.pow_le_pow_right (by norm_num) hgap

/-- At the actual admissible-code length the same horizon exponent survives.
For an original two-bit missing word the exponent is again `14`. -/
@[blueprint (title := "The admissible-code transfer still needs a polynomially long horizon")]
theorem admissible_transferred_horizon_lower {D : ℕ} (hD : ¬ IsSquare D)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hne : w ≠ []) (M N : ℕ)
    (hcount : ∀ z ∈ admissibleCodes w (range (M + 1)) ((M + 1) ^ 2),
      (missingRadicands
        (padWord 2 (paddedTransferLength w.length ((M + 1) ^ 2)) z)
        (D * (M + 1) ^ 2) N).card < M) :
    (M + 1) ^ (2 * (w.length * 2 ^ w.length - 1)) < D * N := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hne
  have h := (twice_transfer_dictionary_lower hk ((M + 1) ^ 2)).trans_le
    (admissible_observation_budget_necessary hD w hw hne M N hcount)
  have hcancel : ((M + 1) ^ 2) ^ (w.length * 2 ^ w.length) <
      D * (M + 1) ^ 2 * N := by
    have h' : 2 * (((M + 1) ^ 2) ^ (w.length * 2 ^ w.length)) <
        2 * (D * (M + 1) ^ 2 * N) := by simpa only [mul_assoc] using h
    exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp h'
  have hkpos : 0 < w.length * 2 ^ w.length := Nat.mul_pos hk (by positivity)
  have he : ((M + 1) ^ 2) ^ (w.length * 2 ^ w.length) =
      ((M + 1) ^ 2) ^ (w.length * 2 ^ w.length - 1) * (M + 1) ^ 2 := by
    calc
      _ = ((M + 1) ^ 2) ^ ((w.length * 2 ^ w.length - 1) + 1) :=
        congrArg _ (Nat.sub_add_cancel (by omega : 1 ≤ w.length * 2 ^ w.length)).symm
      _ = _ := pow_succ _ _
  rw [he] at hcancel
  have hh : ((M + 1) ^ 2) ^ (w.length * 2 ^ w.length - 1) * (M + 1) ^ 2 <
      (D * N) * (M + 1) ^ 2 := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hcancel
  have hc := (Nat.mul_lt_mul_right (by positivity : 0 < (M + 1) ^ 2)).mp hh
  simpa only [pow_mul] using hc

end NormalNumbers.BorelClass.RestrictedWordSquareClass
