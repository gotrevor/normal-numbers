/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TranslateRecurrence
import NormalNumbers.SqrtTwoRoutes.HexCount

/-!
# Six translate streams do not suffice: an exact periodic witness

`TranslateRecurrence.member_of_translates` needs the plain trio and the eight translate streams
`m x + j/15` (`m = 1, 3`, `j ∈ {1, 2, 4, 8}`).  Here is a nonimplication for one six-subset:
the rational number `y = B / (2^2288 - 1)` (`B` built in
`experiments/hexcount/periodic_witness.py` from an integer zero-mean circulation in maximal set
19, an 80-step connector, 24 repetitions and an Euler circuit)

* keeps every coarse cell `cell y n` in maximal set 19 (`trapped`), so no member of `y, 3y, 5y`
  has all eight triples recurrent (`not_member`);
* has, over each period of `2288` digits, ones counts within `2288/215` of `1144` for the nine
  streams `y, 3y, 5y, y + 1/15, y + 2/15, y + 4/15, y + 8/15, 3y + 1/15, 3y + 2/15`
  (`counts_ok`), hence at every multiple of the period (`six_insufficient`);
* fails the remaining streams `3y + 4/15`, `3y + 8/15` badly (`teeth`: period counts 1348 and
  1273), as `member_of_translates` requires.

So the plain trio plus the translate streams `(1,1), (1,2), (1,4), (1,8), (3,1), (3,2)`, each
balanced within `N/215` at arbitrarily large `N`, do not force a fully recurrent member.  The
witness is rational; it is consistent with `member_of_rotated` (the `m = 3` rotated total is far
from balanced).  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixInsufficient

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence

/-- The period. -/
@[irreducible] def P : ℕ := 2288

/-- The period word, little-endian in base `2^320`. -/
@[irreducible] def B : ℕ := Nat.ofDigits (2 ^ 320) [
  0xc330c330c330c330c330c330c330c330c330c330c330c330c330c330c330c330c330c330c330c33,
  0xfcfcfcfcfcfcffffffffffffffffffffffffffe70c333333333333333333333333330c330c330c33,
  0x66666666666666666666666666666666666666667cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc,
  0xcccccccccccccccccccccccccccccccccccccccccccccce666666666666666666666666666666666,
  0x86398639863986398639863986333333333333333333333333338ccccccccccccccccccccccccccc,
  0x86398639863986398639863986398639863986398639863986398639863986398639863986398639,
  0x86398639863986398639863986398639863986398639863986398639863986398639863986398639,
  0xc7386398639]

/-- `2^P - 1`. -/
@[irreducible] def Q : ℕ := 2 ^ P - 1

/-- The cell mask of maximal set 19 (`TranslateRecurrenceData.q19`). -/
@[irreducible] def mask19 : ℕ := 1184467657635314704396825773874378784

/-- The witness. -/
noncomputable def y : ℝ := (B : ℝ) / Q

theorem Q_gt_one : 1 < Q := by unfold Q P; decide +kernel

theorem pow_P_mod : 2 ^ P % Q = 1 := by unfold Q P; decide +kernel

theorem periodic (A n : ℕ) : A * 2 ^ (n + P) % Q = A * 2 ^ n % Q := by
  rw [pow_add, ← mul_assoc, Nat.mul_mod, pow_P_mod, mul_one, Nat.mod_mod]

theorem reduce (A n : ℕ) : A * 2 ^ n % Q = A * 2 ^ (n % P) % Q := by
  have key : ∀ k r, A * 2 ^ (r + P * k) % Q = A * 2 ^ r % Q := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih => rw [show r + P * (k + 1) = (r + P * k) + P by ring, periodic, ih]
  conv_lhs => rw [← Nat.mod_add_div n P]
  exact key _ _

theorem fract_div (A n : ℕ) :
    Int.fract (2 ^ n * ((A : ℝ) / Q)) = ((A * 2 ^ n % Q : ℕ) : ℝ) / Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (by have := Q_gt_one; omega : 0 < Q)
  have hdm := Nat.div_add_mod (A * 2 ^ n) Q
  have e : (2 : ℝ) ^ n * ((A : ℝ) / Q) =
      ((A * 2 ^ n / Q : ℕ) : ℝ) + ((A * 2 ^ n % Q : ℕ) : ℝ) / Q := by
    have : ((A * 2 ^ n : ℕ) : ℝ) = Q * ((A * 2 ^ n / Q : ℕ) : ℝ) + ((A * 2 ^ n % Q : ℕ) : ℝ) := by
      exact_mod_cast hdm.symm
    push_cast at this
    field_simp
    linarith
  rw [e, Int.fract_natCast_add, Int.fract_eq_self]
  have hlt : ((A * 2 ^ n % Q : ℕ) : ℝ) < Q := by
    exact_mod_cast Nat.mod_lt _ (by have := Q_gt_one; omega)
  exact ⟨by positivity, by rw [div_lt_one hQ]; exact hlt⟩

theorem cell_eq (n : ℕ) : cell y n = 120 * (B * 2 ^ (n % P) % Q) / Q := by
  unfold cell y
  rw [fract_div, ← reduce, ← mul_div_assoc]
  exact_mod_cast Nat.floor_div_eq_div (K := ℝ) (120 * (B * 2 ^ n % Q)) Q

/-- One period of cells stays in set 19 (kernel check). -/
theorem trap_period :
    (List.range P).all (fun n => mask19.testBit (120 * (B * 2 ^ n % Q) / Q)) = true := by
  unfold P B Q mask19; decide +kernel

theorem trapped (n : ℕ) : mask19.testBit (cell y n) = true := by
  rw [cell_eq]
  exact List.all_eq_true.mp trap_period _
    (List.mem_range.mpr (Nat.mod_lt _ (by unfold P; decide)))

theorem mask19_mem : maxima.any (fun p => p.2 == mask19) = true := by
  unfold maxima mask19; decide +kernel

theorem not_member :
    ¬ ((∀ t < 8, Rec3 y t) ∨ (∀ t < 8, Rec3 (3 * y) t) ∨ ∀ t < 8, Rec3 (5 * y) t) := by
  rw [member_iff_escapes]
  intro h
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp mask19_mem
  obtain ⟨n, -, hn⟩ := h p hp 0
  rw [beq_iff_eq.mp heq, trapped] at hn
  exact Bool.noConfusion hn

/-! ## Digit counts -/

/-- The numerator of the stream `m y + j/15` over `Q`. -/
def num (m j : ℕ) : ℕ := m * B + j * (Q / 15)

theorem Q_dvd : Q / 15 * 15 = Q := by unfold Q P; decide +kernel

theorem stream_eq (m j : ℕ) : stream m j y = (num m j : ℝ) / Q := by
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast (by have := Q_gt_one; omega : Q ≠ 0)
  have h15 : ((Q / 15 : ℕ) : ℝ) = Q / 15 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast Q_dvd
  unfold stream y num
  push_cast
  rw [h15]
  field_simp

theorem floor_div_nat (c : ℕ) : ⌊((c : ℕ) : ℝ) / Q⌋ = ((c / Q : ℕ) : ℤ) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (by have := Q_gt_one; omega : 0 < Q)
  have hdm : ((c : ℕ) : ℝ) = Q * ((c / Q : ℕ) : ℝ) + ((c % Q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod c Q).symm
  have hlt : ((c % Q : ℕ) : ℝ) < Q := by
    exact_mod_cast Nat.mod_lt _ (by have := Q_gt_one; omega)
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hQ]; nlinarith
  · rw [div_lt_iff₀ hQ]; nlinarith

/-- The binary digit `n` of `m y + j/15`. -/
def dig (m j n : ℕ) : ℕ := 2 * (num m j * 2 ^ n % Q) / Q

theorem dg_eq (m j n : ℕ) : (dg (stream m j y) n : ℤ) = dig m j n := by
  rw [PairSqrtCount.dg_eq_floor, stream_eq, fract_div, ← mul_div_assoc]
  have := floor_div_nat (2 * (num m j * 2 ^ n % Q))
  push_cast at this ⊢
  rw [this]; rfl

theorem dig_periodic (m j n : ℕ) : dig m j (n + P) = dig m j n := by
  unfold dig; rw [periodic]

theorem dig_shift (m j k i : ℕ) : dig m j (k * P + i) = dig m j i := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k + 1) * P + i = (k * P + i) + P by ring, dig_periodic, ih]

theorem ones_blocks (m j k : ℕ) :
    (onesCount (stream m j y) (k * P) : ℤ) =
      k * ∑ n ∈ Finset.range P, (dig m j n : ℤ) := by
  rw [HexSixNine.onesCount_int]
  simp only [dg_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * P = k * P + P by ring, Finset.sum_range_add, ih]
    simp only [dig_shift]
    push_cast; ring

/-- The nine chosen streams. -/
def chosen : List (ℕ × ℕ) :=
  [(1, 0), (3, 0), (5, 0), (1, 1), (1, 2), (1, 4), (1, 8), (3, 1), (3, 2)]

/-- Period counts are within `P/215` of `P/2` for the chosen streams (kernel check). -/
theorem counts_ok : chosen.all (fun p => decide
    (215 * ((2 * ∑ n ∈ Finset.range P, (dig p.1 p.2 n : ℤ)) - P).natAbs ≤ 2 * P)) = true := by
  unfold chosen dig num P Q B; decide +kernel

/-- The other two translate streams are far from balanced (kernel check). -/
theorem teeth :
    ∑ n ∈ Finset.range P, dig 3 4 n = 1348 ∧ ∑ n ∈ Finset.range P, dig 3 8 n = 1273 := by
  unfold dig num P Q B; decide +kernel

/-- **Nonimplication.**  The plain trio and six translate streams, balanced within `N/215` at
arbitrarily large `N`, do not force a fully recurrent member of the trio. -/
theorem six_insufficient : ∃ x : ℝ,
    (∀ L : ℕ, ∃ N ≥ L, ∀ p ∈ chosen,
      |(onesCount (stream p.1 p.2 x) N : ℝ) - N / 2| ≤ N / 215) ∧
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) := by
  refine ⟨y, fun L => ⟨L * P, ?_, fun p hp => ?_⟩, not_member⟩
  · have : 1 ≤ P := by unfold P; decide
    nlinarith
  · have hc := List.all_eq_true.mp counts_ok p hp
    simp only [decide_eq_true_eq] at hc
    set c := ∑ n ∈ Finset.range P, (dig p.1 p.2 n : ℤ)
    have hb := ones_blocks p.1 p.2 L
    have hcz : (215 : ℤ) * |2 * c - P| ≤ 2 * P := by
      have h1 : ((215 * (2 * c - P).natAbs : ℕ) : ℤ) ≤ ((2 * P : ℕ) : ℤ) := by exact_mod_cast hc
      push_cast at h1
      exact h1
    have hr : (215 : ℝ) * |2 * (c : ℝ) - P| ≤ 2 * P := by exact_mod_cast hcz
    have hbr : (onesCount (stream p.1 p.2 y) (L * P) : ℝ) = L * c := by
      have h2 : ((onesCount (stream p.1 p.2 y) (L * P) : ℤ) : ℝ) = (((L : ℤ) * c : ℤ) : ℝ) := by
        rw [hb]
      push_cast at h2
      exact h2
    rw [hbr]
    push_cast
    have hL : (0 : ℝ) ≤ L := by positivity
    rw [show (L : ℝ) * c - L * P / 2 = L * (2 * c - P) / 2 by ring, abs_div, abs_mul,
      abs_of_nonneg hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hr hL
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [abs_nonneg (2 * (c : ℝ) - P)]

end NormalNumbers.SqrtTwoRoutes.SixInsufficient
