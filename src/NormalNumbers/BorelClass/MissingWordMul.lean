/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.SqrtTwoRoutes.WordAvoidCodes
import NormalNumbers.SqrtTwoRoutes.TrioMaskWords

/-!
# A uniform missing word after integer multiplication

The finite carry cover has at most `m * (2^k - 1)^t` elements when the
input avoids one fixed binary word of length `k`.  Once this is below
`2^(k*t)`, a single output word is absent from every such multiplied input.
The explicit depth is logarithmic in the multiplier, with a constant depending
on the original word. This supplies no exceptional-radicand upper bound.
-/

namespace NormalNumbers.BorelClass.MissingWordMul

open NormalNumbers SqrtTwoRoutes Finset
open SqrtTwoRoutes.WordAvoidCodes SqrtTwoRoutes.RecurrentComplexity

/-- All possible output codes, retaining every possible final carry. -/
def carryCover (w : List ℕ) (m t : ℕ) : Finset ℕ :=
  (allowed (2 ^ w.length) (blockNatVal 2 w) t ×ˢ range m).image
    fun p => (m * p.1 + p.2) % 2 ^ (w.length * t)

theorem carryCover_card (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (m t : ℕ) :
    (carryCover w m t).card ≤ m * (2 ^ w.length - 1) ^ t := by
  calc
    (carryCover w m t).card ≤
        (allowed (2 ^ w.length) (blockNatVal 2 w) t ×ˢ range m).card := card_image_le
    _ = (allowed (2 ^ w.length) (blockNatVal 2 w) t).card * m := by simp
    _ ≤ (2 ^ w.length - 1) ^ t * m :=
      Nat.mul_le_mul_right m (allowed_card (blockNatVal_lt 2 w hw) t)
    _ = _ := Nat.mul_comm _ _

theorem orb_eq_orbit (x : ℝ) (n : ℕ) :
    TwoFrequency.orb x n = orbit 2 x n := by
  simp only [TwoFrequency.orb, orbit, Nat.cast_ofNat, mul_comm]

theorem qk_eq_label (x : ℝ) (k t n : ℕ) :
    qk x (k * t) n = label (orbit 2 x n) k t := by
  rw [qk, orb_eq_orbit, Int.floor_toNat]
  simp only [label, Int.fract_eq_self.mpr (orbit_mem_Ico 2 x n), mul_comm]

theorem occursAt_orbit_iff (x : ℝ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (n i : ℕ) : OccursAt 2 (orbit 2 x n) w i ↔ OccursAt 2 x w (n + i) := by
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ hw,
    occursAt_iff_orbit_mem 2 le_rfl _ _ hw, WallRational.orbit_shift]
  rfl

/-- The finite cover works at an arbitrary start and needs only finitely many
aligned missing occurrences, not an infinite avoidance hypothesis. -/
theorem qk_mul_mem_carryCover (x : ℝ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    {m : ℕ} (hm : 0 < m) (t n : ℕ)
    (hmiss : ∀ i < t, ¬ OccursAt 2 x w (n + w.length * i)) :
    qk ((m : ℝ) * x) (w.length * t) n ∈ carryCover w m t := by
  rw [TrioMaskWords.qk_mul]
  apply mem_image.mpr
  refine ⟨(qk x (w.length * t) n,
    ⌊(m : ℝ) * TwoFrequency.orb x (n + w.length * t)⌋₊), ?_, rfl⟩
  apply mem_product.mpr
  constructor
  · rw [qk_eq_label]
    apply label_mem _ w hw t
    intro i hi hh
    exact hmiss i hi ((occursAt_orbit_iff x w hw n _).mp hh)
  · rw [mem_range, orb_eq_orbit,
      Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (orbit_mem_Ico 2 x _).1)]
    exact mul_lt_of_lt_one_right (by positivity) (orbit_mem_Ico 2 x _).2

/-- A block of `b` independent exclusions loses at least half of all codes. -/
theorem twice_pred_pow_le (b : ℕ) (hb : 2 ≤ b) :
    2 * (b - 1) ^ b ≤ b ^ b := by
  have h := pow_add_mul_le_add_pow (a := b - 1) (b := 1)
    (Nat.zero_le _) (Nat.zero_le _) b
  simp only [Nat.cast_id, mul_one, Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  have he : (b - 1) ^ b = (b - 1) * (b - 1) ^ (b - 1) := by
    calc (b - 1) ^ b = (b - 1) ^ ((b - 1) + 1) := congrArg _ (by omega)
      _ = _ := pow_succ' _ _
  have hm := Nat.mul_le_mul_right ((b - 1) ^ (b - 1)) (Nat.sub_le b 1)
  omega

/-- The loss from a missing block eventually beats all multiplication carries. -/
theorem carry_entropy_lt (b m : ℕ) (hb : 2 ≤ b) :
    m * (b - 1) ^ (b * (Nat.log 2 m + 1)) < b ^ (b * (Nat.log 2 m + 1)) := by
  let a := Nat.log 2 m + 1
  have hm : m < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) m
  have hp : 0 < (b - 1) ^ (b * a) := pow_pos (by omega) _
  have h := Nat.pow_le_pow_left (twice_pred_pow_le b hb) a
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  exact (Nat.mul_lt_mul_of_pos_right hm hp).trans_le h

/-- Number of aligned input blocks used by the uniform output witness. -/
def transferBlocks (k m : ℕ) : ℕ := 2 ^ k * (Nat.log 2 m + 1)

/-- The witness length is `k * 2^k * (floor(log₂ m) + 1)`. -/
def transferLength (k m : ℕ) : ℕ := k * transferBlocks k m

theorem occursAt_iff_qk (x : ℝ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (n : ℕ) :
    OccursAt 2 x w n ↔ qk x w.length n = blockNatVal 2 w := by
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ hw]
  have hf := mem_Ico_div_pow_iff_floor_eq 2 le_rfl (orbit 2 x n)
    w.length (blockNatVal 2 w)
  simp only [Int.cast_natCast] at hf
  rw [hf]
  have hq := qk_cast x w.length n
  rw [orb_eq_orbit, mul_comm] at hq
  constructor
  · intro h
    exact_mod_cast hq.trans h
  · intro h
    simpa only [Nat.cast_ofNat, h] using hq.symm

/-- One output word works uniformly for every real input avoiding the given word
at the indicated aligned starts. The conclusion is finite and valid at boundaries. -/
@[blueprint (title := "A logarithmic-length missing word survives integer multiplication")]
theorem exists_uniform_missing_word (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hne : w ≠ []) {m : ℕ} (hm : 0 < m) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧ v.length = transferLength w.length m ∧
      ∀ (x : ℝ) (n : ℕ),
        (∀ i < transferBlocks w.length m, ¬ OccursAt 2 x w (n + w.length * i)) →
        ¬ OccursAt 2 ((m : ℝ) * x) v n := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hne
  have hb : 2 ≤ 2 ^ w.length := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let t := transferBlocks w.length m
  have hc : (carryCover w m t).card < (range (2 ^ (w.length * t))).card := by
    rw [card_range]
    apply (carryCover_card w hw m t).trans_lt
    simpa only [t, transferBlocks, pow_mul] using carry_entropy_lt (2 ^ w.length) m hb
  obtain ⟨z, hz, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
  have hz' := mem_range.mp hz
  let v := padWord 2 (w.length * t) z
  have hv : ∀ d ∈ v, d < 2 := padWord_digits_lt le_rfl _ _
  have hlen : v.length = w.length * t := length_padWord le_rfl hz'
  refine ⟨v, hv, hlen, ?_⟩
  intro x n hmiss hhit
  have he := (occursAt_iff_qk _ _ hv n).mp hhit
  rw [hlen, show blockNatVal 2 v = z from blockNatVal_padWord le_rfl _ _] at he
  exact hnot (he ▸ qk_mul_mem_carryCover x w hw hm t n hmiss)

/-- The same output word can avoid every member of a finite multiplier family. -/
def familyCover (w : List ℕ) (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  S.biUnion fun m => carryCover w m t

theorem familyCover_card (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (S : Finset ℕ) (t : ℕ) :
    (familyCover w S t).card ≤ (∑ m ∈ S, m) * (2 ^ w.length - 1) ^ t := by
  calc
    (familyCover w S t).card ≤ ∑ m ∈ S, (carryCover w m t).card := card_biUnion_le
    _ ≤ ∑ m ∈ S, m * (2 ^ w.length - 1) ^ t :=
      sum_le_sum fun m _ => carryCover_card w hw m t
    _ = _ := (sum_mul ..).symm

/-- The witness is chosen before the input, the multiplier, and the start.
Its length depends only on the missing input word and the total carry budget. -/
@[blueprint (title := "A common missing word for a finite family of integer multiples")]
theorem exists_family_missing_word (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hne : w ≠ []) (S : Finset ℕ) (B : ℕ) (hB : ∑ m ∈ S, m ≤ B) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧ v.length = transferLength w.length B ∧
      ∀ m ∈ S, 0 < m → ∀ (x : ℝ) (n : ℕ),
        (∀ i < transferBlocks w.length B, ¬ OccursAt 2 x w (n + w.length * i)) →
        ¬ OccursAt 2 ((m : ℝ) * x) v n := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hne
  have hb : 2 ≤ 2 ^ w.length := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let t := transferBlocks w.length B
  have hc : (familyCover w S t).card < (range (2 ^ (w.length * t))).card := by
    rw [card_range]
    apply (familyCover_card w hw S t).trans_lt
    apply (Nat.mul_le_mul_right _ hB).trans_lt
    simpa only [t, transferBlocks, pow_mul] using carry_entropy_lt (2 ^ w.length) B hb
  obtain ⟨z, hz, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
  have hz' := mem_range.mp hz
  let v := padWord 2 (w.length * t) z
  have hv : ∀ d ∈ v, d < 2 := padWord_digits_lt le_rfl _ _
  have hlen : v.length = w.length * t := length_padWord le_rfl hz'
  refine ⟨v, hv, hlen, ?_⟩
  intro m hm hm0 x n hmiss hhit
  have he := (occursAt_iff_qk _ _ hv n).mp hhit
  rw [hlen, show blockNatVal 2 v = z from blockNatVal_padWord le_rfl _ _] at he
  exact hnot (mem_biUnion.mpr
    ⟨m, hm, he ▸ qk_mul_mem_carryCover x w hw hm0 t n hmiss⟩)

/-- Global avoidance transfers with the same logarithmic word-length bound. -/
theorem missing_word_mul (x : ℝ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hne : w ≠ []) (hmiss : ∀ n, ¬ OccursAt 2 x w n) {m : ℕ} (hm : 0 < m) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧ v.length = transferLength w.length m ∧
      ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) v n := by
  obtain ⟨v, hv, hlen, h⟩ := exists_uniform_missing_word w hw hne hm
  exact ⟨v, hv, hlen, fun n => h x n (fun _ _ => hmiss _)⟩

/-- In a finite observation window there are at most `#S * N` observed codes.
Thus a word can miss every sampled stream simply because the observation is too
short. This is a negative control for prospective uniform word-count estimates. -/
@[blueprint (title := "A short observation window leaves a common missing word in any finite family")]
theorem exists_common_missing_of_short {α : Type*} (S : Finset α) (x : α → ℝ)
    (L N : ℕ) (hshort : S.card * N < 2 ^ L) :
    ∃ v : List ℕ, (∀ d ∈ v, d < 2) ∧ v.length = L ∧
      ∀ a ∈ S, ∀ n < N, ¬ OccursAt 2 (x a) v n := by
  classical
  let seen := (S ×ˢ range N).image fun p => qk (x p.1) L p.2
  have hc : seen.card < (range (2 ^ L)).card := by
    apply card_image_le.trans_lt
    simpa using hshort
  obtain ⟨z, hz, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
  let v := padWord 2 L z
  have hv : ∀ d ∈ v, d < 2 := padWord_digits_lt le_rfl _ _
  have hlen : v.length = L := length_padWord le_rfl (mem_range.mp hz)
  refine ⟨v, hv, hlen, ?_⟩
  intro a ha n hn hhit
  have he := (occursAt_iff_qk _ _ hv n).mp hhit
  rw [hlen, show blockNatVal 2 v = z from blockNatVal_padWord le_rfl _ _] at he
  exact hnot (mem_image.mpr ⟨(a, n), mem_product.mpr ⟨ha, mem_range.mpr hn⟩, he⟩)

/-- With no input blocks, every positive carry cover contains the sole empty code.
This checks the strict counting threshold at its degenerate endpoint. -/
theorem carryCover_zero (w : List ℕ) {m : ℕ} (hm : 0 < m) :
    carryCover w m 0 = {0} := by
  ext z
  simp only [carryCover, mul_zero, pow_zero, Nat.mod_one, mem_image,
    mem_product, allowed, mem_singleton, mem_range]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl
    exact ⟨(0, 0), ⟨rfl, hm⟩, rfl⟩

end NormalNumbers.BorelClass.MissingWordMul
