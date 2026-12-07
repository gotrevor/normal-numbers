/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.DeepPrefix
import NormalNumbers.PowerBaseReal

/-!
# From a second moment of cell counts to a better exponent

`cellCount X ℓ k` counts the non-square `D < X` whose first `ℓ` fractional binary digits of `√D`
spell `k`.  If the counts have a Poisson-sized second moment (`CellVariance`, an **open
premise**, supported by `experiments/borel_class/second_moment_probe.py` up to depth
`log₂ X + 2` at `X ≤ 2^18`), Cauchy–Schwarz over the `fib (ℓ + 2)` cells with no `11` gives
`X (φ/2)^ℓ + (φ^ℓ X^κ)^(1/2)` exceptions: with `κ = 1` the exponent `0.766` at depth
`0.766 log₂ X`, below the `0.847` of `sqrt_free_le`.

**Weight.**  A proved transfer from an unproved premise.  The premise is not a literature
theorem; the nearest is a 2026 preprint second moment of `Σ e(h√a)` over all frequencies.
-/

namespace NormalNumbers.BorelClass.SqrtBlock

open NormalNumbers

open Classical in
/-- Non-square `D < X` whose first `ℓ` fractional binary digits of `√D` spell the word `k`. -/
noncomputable def cellCount (X ℓ k : ℕ) : ℕ :=
  ((Finset.range X).filter fun D : ℕ => ¬ IsSquare D ∧ Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ = k).card

/-- **Open premise.**  The cell counts at depth `ℓ X` have second moment `O(X^κ)` about the
mean `X / 2^(ℓ X)`.  The Poisson size is `κ = 1`. -/
def CellVariance (ℓ : ℕ → ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ X : ℕ,
    ∑ k ∈ Finset.range (2 ^ ℓ X), ((cellCount X (ℓ X) k : ℝ) - X / 2 ^ ℓ X) ^ 2 ≤ C * (X : ℝ) ^ κ

private theorem digitOf_eq_digitOf_fract_of_nonneg (b : ℕ) (hb : 1 ≤ b) (x : ℝ)
    (hx : 0 ≤ x) (i : ℕ) : digitOf b x i = digitOf b (Int.fract x) i := by
  unfold digitOf
  have hbZpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  set M : ℤ := ⌊x⌋ * (b : ℤ) ^ (i + 1) with hMdef
  have hxeq : x * (b : ℝ) ^ (i + 1) = Int.fract x * (b : ℝ) ^ (i + 1) + (M : ℝ) := by
    rw [hMdef]
    push_cast
    rw [Int.fract]
    ring
  rw [hxeq, Int.floor_add_intCast]
  have hA : 0 ≤ ⌊Int.fract x * (b : ℝ) ^ (i + 1)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hMge : 0 ≤ (⌊x⌋ : ℤ) := Int.floor_nonneg.mpr hx
  have hbpos : (0 : ℤ) < (b : ℤ) ^ (i + 1) := by positivity
  set A : ℤ := ⌊Int.fract x * (b : ℝ) ^ (i + 1)⌋
  have hMnn : 0 ≤ M := mul_nonneg hMge hbpos.le
  rw [Int.toNat_add hA hMnn]
  have hMdvd : b ∣ M.toNat := by
    have hdvd : (b : ℤ) ∣ M := Dvd.dvd.mul_left (dvd_pow_self (b : ℤ) (Nat.succ_ne_zero i)) _
    obtain ⟨k, hk⟩ := hdvd
    have hknn : 0 ≤ k := by
      by_contra hcon
      push Not at hcon
      have hneg : (b : ℤ) * k < 0 := mul_neg_of_pos_of_neg hbZpos hcon
      rw [← hk] at hneg
      linarith
    refine ⟨k.toNat, ?_⟩
    rw [hk, Int.toNat_mul (by positivity) hknn]
    simp
  obtain ⟨k, hk⟩ := hMdvd
  rw [hk, Nat.add_mul_mod_self_left]

private theorem digitOf_sqrt_eq_one_iff_testBit (D ℓ n : ℕ) (hn : n < ℓ) :
    digitOf 2 (Int.fract (Real.sqrt D)) n = 1 ↔
      (Nat.sqrt (D * 4 ^ ℓ)).testBit (ℓ - 1 - n) = true := by
  have hsqrt0 : (0 : ℝ) ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hpow : n + 1 + (ℓ - (n + 1)) = ℓ := by omega
  have hfloorNat :
      ⌊Real.sqrt D * ((2 : ℕ) : ℝ) ^ (n + 1)⌋₊ =
        Nat.sqrt (D * 4 ^ ℓ) / 2 ^ (ℓ - (n + 1)) := by
    rw [NormalNumbers.PowerBase.floorNat_pow (b := 2) (by norm_num) (Real.sqrt D)
      (ℓ - (n + 1)) (n + 1)]
    congr 1
    rw [hpow]
    rw [mul_comm]
    change (⌊(2 : ℝ) ^ ℓ * Real.sqrt D⌋ : ℤ).toNat = _
    rw [floor_two_pow_mul_sqrt, Int.toNat_natCast]
  rw [← digitOf_eq_digitOf_fract_of_nonneg 2 (by norm_num) (Real.sqrt D) hsqrt0 n,
    NormalNumbers.PowerBase.digitOf_eq_floorNat, hfloorNat]
  rw [show ℓ - 1 - n = ℓ - (n + 1) by omega]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

private theorem occursAt_pair_one_iff (x : ℝ) (n : ℕ) :
    OccursAt 2 x [1, 1] n ↔
      digitOf 2 (Int.fract x) n = 1 ∧ digitOf 2 (Int.fract x) (n + 1) = 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num)⟩
  · rintro ⟨h0, h1⟩ j hj
    have hj2 : j < 2 := by simpa using hj
    interval_cases j
    · simpa using h0
    · simpa using h1

/-- **FROZEN.**  A word of `ℓ` bits has no `11` exactly when the number does. -/
theorem prefixFree_iff_word (D ℓ : ℕ) :
    PrefixFree ℓ (Real.sqrt D) ↔
      ∀ i, i + 1 < ℓ → ¬ ((Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ).testBit i ∧
        (Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ).testBit (i + 1)) := by
  let q := Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ
  have hbit : ∀ n, n < ℓ →
      (digitOf 2 (Int.fract (Real.sqrt D)) n = 1 ↔ q.testBit (ℓ - 1 - n) = true) := by
    intro n hn
    rw [digitOf_sqrt_eq_one_iff_testBit D ℓ n hn]
    rw [Nat.testBit_mod_two_pow]
    simp [show ℓ - 1 - n < ℓ by omega]
  constructor
  · intro hfree i hi hbits
    change q.testBit i = true ∧ q.testBit (i + 1) = true at hbits
    let n := ℓ - 2 - i
    have hn : n + 1 < ℓ := by dsimp [n]; omega
    apply hfree n hn
    rw [occursAt_pair_one_iff]
    constructor
    · rw [hbit n (by omega), show ℓ - 1 - n = i + 1 by dsimp [n]; omega]
      exact hbits.2
    · rw [show n + 1 = ℓ - 1 - i by dsimp [n]; omega,
        hbit (ℓ - 1 - i) (by omega)]
      rw [show ℓ - 1 - (ℓ - 1 - i) = i by omega]
      exact hbits.1
  · intro hbits n hn hoccur
    have hpair := hbits (ℓ - 2 - n) (by omega)
    apply hpair
    change q.testBit (ℓ - 2 - n) = true ∧ q.testBit ((ℓ - 2 - n) + 1) = true
    rw [occursAt_pair_one_iff] at hoccur
    constructor
    · have hd := hoccur.2
      rw [hbit (n + 1) (by omega), show ℓ - 1 - (n + 1) = ℓ - 2 - n by omega] at hd
      exact hd
    · have hd := hoccur.1
      rw [hbit n (by omega), show ℓ - 1 - n = (ℓ - 2 - n) + 1 by omega] at hd
      exact hd

private def freeBits : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => {0, 1}
  | m + 2 => (freeBits (m + 1)).image (Nat.bit false) ∪
      (freeBits m).image (fun k => Nat.bit true (Nat.bit false k))

private theorem mem_freeBits_iff : ∀ ℓ k,
    k ∈ freeBits ℓ ↔
      k < 2 ^ ℓ ∧ ∀ i, i + 1 < ℓ → ¬ (k.testBit i ∧ k.testBit (i + 1))
  | 0, k => by
      simp only [freeBits, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hk, -⟩
        norm_num at hk ⊢
        omega
  | 1, k => by
      simp only [freeBits, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨hk, -⟩
        norm_num at hk ⊢
        omega
  | m + 2, k => by
      simp only [freeBits, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · obtain ⟨hrlt, hrfree⟩ := (mem_freeBits_iff (m + 1) r).mp hr
          constructor
          · simp only [Nat.bit_false]
            rw [pow_add, pow_two]
            omega
          · intro i hi
            cases i with
            | zero => simp
            | succ i =>
                simp only [Nat.testBit_bit_succ]
                exact hrfree i (by omega)
        · obtain ⟨hrlt, hrfree⟩ := (mem_freeBits_iff m r).mp hr
          constructor
          · simp only [Nat.bit_true, Nat.bit_false]
            rw [pow_add, pow_two]
            omega
          · intro i hi
            cases i with
            | zero =>
                intro h
                have hz : (Nat.bit true (Nat.bit false r)).testBit 1 = false :=
                  (Nat.testBit_bit_succ 0 true (Nat.bit false r)).trans
                    (Nat.testBit_bit_zero false r)
                exact Bool.false_ne_true (hz.symm.trans h.2)
            | succ i =>
                cases i with
                | zero =>
                    intro h
                    have hz : (Nat.bit true (Nat.bit false r)).testBit 1 = false :=
                      (Nat.testBit_bit_succ 0 true (Nat.bit false r)).trans
                        (Nat.testBit_bit_zero false r)
                    exact Bool.false_ne_true (hz.symm.trans h.1)
                | succ i =>
                    change ¬ ((Nat.bit true (Nat.bit false r)).testBit (i + 2) ∧
                      (Nat.bit true (Nat.bit false r)).testBit (i + 3))
                    simp only [Nat.testBit_bit_succ]
                    exact hrfree i (by omega)
      · rintro ⟨hklt, hkfree⟩
        cases h0 : k.bodd with
        | false =>
            apply Or.inl
            refine ⟨k.div2, ?_, ?_⟩
            · apply (mem_freeBits_iff (m + 1) k.div2).mpr
              constructor
              · rw [Nat.div2_val, Nat.div_lt_iff_lt_mul (by norm_num)]
                simpa [pow_succ] using hklt
              · intro i hi
                have h := hkfree (i + 1) (by omega)
                rw [← k.bit_bodd_div2, h0] at h
                simpa only [Nat.testBit_bit_succ] using h
            · simpa [h0] using k.bit_bodd_div2
        | true =>
            have h1 : k.div2.bodd = false := by
              have h := hkfree 0 (by omega)
              rw [← k.bit_bodd_div2, h0] at h
              simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ] at h
              cases hb : k.div2.bodd <;> simp_all [Nat.bodd]
            apply Or.inr
            refine ⟨k.div2.div2, ?_, ?_⟩
            · apply (mem_freeBits_iff m k.div2.div2).mpr
              constructor
              · rw [Nat.div2_val, Nat.div2_val, Nat.div_div_eq_div_mul,
                  Nat.div_lt_iff_lt_mul (by norm_num)]
                norm_num [pow_succ, mul_assoc] at hklt ⊢
                exact hklt
              · intro i hi
                have h := hkfree (i + 2) (by omega)
                rw [← k.bit_bodd_div2, h0, ← k.div2.bit_bodd_div2, h1] at h
                simpa only [Nat.testBit_bit_succ] using h
            · have hd : Nat.bit false k.div2.div2 = k.div2 := by
                simpa [h1] using k.div2.bit_bodd_div2
              rw [hd]
              simpa [h0] using k.bit_bodd_div2

private theorem card_freeBits : ∀ ℓ, (freeBits ℓ).card = Nat.fib (ℓ + 2)
  | 0 => by simp [freeBits]
  | 1 => by decide
  | m + 2 => by
      let A := (freeBits (m + 1)).image (Nat.bit false)
      let B := (freeBits m).image (fun k => Nat.bit true (Nat.bit false k))
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro k hkA hkB
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hkA
        obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hkB
        have := congrArg (fun n : ℕ => n.testBit 0) hb
        simp at this
      have hA : A.card = (freeBits (m + 1)).card := by
        exact Finset.card_image_iff.mpr fun _ _ _ _ h => by simpa [Nat.bit_false] using h
      have hB : B.card = (freeBits m).card := by
        exact Finset.card_image_iff.mpr fun _ _ _ _ h => by simpa [Nat.bit_true, Nat.bit_false] using h
      rw [show freeBits (m + 2) = A ∪ B by rfl, Finset.card_union_of_disjoint hd, hA, hB,
        card_freeBits (m + 1), card_freeBits m]
      have hf : Nat.fib ((m + 2) + 2) = Nat.fib (m + 2) + Nat.fib ((m + 2) + 1) :=
        Nat.fib_add_two
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf.symm

open Classical in
/-- **FROZEN.**  The number of `ℓ`-bit words with no `11` is `fib (ℓ + 2)`. -/
theorem card_free_words (ℓ : ℕ) :
    ((Finset.range (2 ^ ℓ)).filter fun k : ℕ =>
      ∀ i, i + 1 < ℓ → ¬ (k.testBit i ∧ k.testBit (i + 1))).card = Nat.fib (ℓ + 2) := by
  rw [← card_freeBits ℓ]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, mem_freeBits_iff]

open Classical in
/-- **FROZEN.**  Cauchy–Schwarz over the `11`-free cells. -/
theorem prefixFree_count_le_of_variance (X ℓ : ℕ) (V : ℝ)
    (hV : ∑ k ∈ Finset.range (2 ^ ℓ), ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2 ≤ V) :
    (((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
      ≤ Nat.fib (ℓ + 2) * (X / 2 ^ ℓ) + Real.sqrt (Nat.fib (ℓ + 2) * V) := by
  let F := (Finset.range (2 ^ ℓ)).filter fun k : ℕ =>
    ∀ i, i + 1 < ℓ → ¬ (k.testBit i ∧ k.testBit (i + 1))
  let S := (Finset.range X).filter fun D : ℕ =>
    ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)
  let w := fun D : ℕ => Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ
  have hw : ∀ D ∈ S, w D ∈ F := by
    intro D hD
    obtain ⟨hDX, -, hfree⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    exact (prefixFree_iff_word D ℓ).mp hfree
  have hfibre : ∀ k ∈ F,
      (S.filter fun D => w D = k).card = cellCount X ℓ k := by
    intro k hk
    unfold cellCount
    apply congrArg Finset.card
    ext D
    simp only [S, w, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hDX, hnsq, -⟩, hwk⟩
      exact ⟨hDX, hnsq, hwk⟩
    · rintro ⟨hDX, hnsq, hwk⟩
      have hkfree := (Finset.mem_filter.mp hk).2
      have hprefix : PrefixFree ℓ (Real.sqrt D) := by
        apply (prefixFree_iff_word D ℓ).mpr
        simpa [w, hwk] using hkfree
      exact ⟨⟨hDX, hnsq, hprefix⟩, hwk⟩
  have hcountNat : S.card = ∑ k ∈ F, cellCount X ℓ k := by
    have hpartition := Finset.card_eq_sum_card_fiberwise (f := w) (s := S) (t := F) hw
    rw [hpartition]
    exact Finset.sum_congr rfl hfibre
  have hcount : (S.card : ℝ) = ∑ k ∈ F, (cellCount X ℓ k : ℝ) := by
    rw [hcountNat, Nat.cast_sum]
  have hFcard : F.card = Nat.fib (ℓ + 2) := by
    exact card_free_words ℓ
  let μ : ℝ := X / 2 ^ ℓ
  let d := fun k : ℕ => (cellCount X ℓ k : ℝ) - μ
  have hsquares : (∑ k ∈ F, d k ^ 2) ≤ V := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => sq_nonneg (d k))).trans
    simpa [F, d, μ] using hV
  have hV0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun k _ => sq_nonneg (d k)) hsquares
  have hdev : (∑ k ∈ F, d k) ≤ Real.sqrt ((F.card : ℝ) * V) := by
    by_cases hsum : ∑ k ∈ F, d k ≤ 0
    · exact hsum.trans (Real.sqrt_nonneg _)
    · have hsum0 : 0 ≤ ∑ k ∈ F, d k := le_of_lt (lt_of_not_ge hsum)
      rw [Real.le_sqrt hsum0 (mul_nonneg (Nat.cast_nonneg _) hV0)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun k => d k) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      calc
        (∑ k ∈ F, d k) ^ 2 ≤ (∑ k ∈ F, d k ^ 2) * (F.card : ℝ) := hcs
        _ = (F.card : ℝ) * ∑ k ∈ F, d k ^ 2 := by ring
        _ ≤ (F.card : ℝ) * V := mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _)
  change (S.card : ℝ) ≤ _
  rw [hcount]
  calc
    (∑ k ∈ F, (cellCount X ℓ k : ℝ)) =
        (F.card : ℝ) * μ + ∑ k ∈ F, d k := by
      dsimp only [d]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (F.card : ℝ) * μ + Real.sqrt ((F.card : ℝ) * V) :=
      add_le_add (le_refl _) hdev
    _ = Nat.fib (ℓ + 2) * (X / 2 ^ ℓ) + Real.sqrt (Nat.fib (ℓ + 2) * V) := by
      rw [hFcard]

/-- **DRAFT (the sharp value of the exponent is about `0.766`).**  A Poisson-sized second moment at
depth `¾ log₂ X` beats the exponent `0.847` of `sqrt_free_le` for non-square `D`. -/
private theorem cellVariance_fib_four_mul_add_two_le : ∀ k : ℕ,
    Nat.fib (4 * k + 2) ≤ 2 * 8 ^ k := by
  have hdouble : ∀ s : ℕ, 1 ≤ s → Nat.fib (s + 1) ≤ 2 * Nat.fib s := by
    intro s hs
    cases s with
    | zero => omega
    | succ t =>
        rw [show t.succ + 1 = t + 2 by omega, Nat.fib_add_two]
        have hmono : Nat.fib t ≤ Nat.fib (t + 1) := by
          simpa only [Nat.succ_eq_add_one] using Nat.fib_mono (Nat.le_succ t)
        omega
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hstep : Nat.fib (4 * k + 2 + 4) ≤ 8 * Nat.fib (4 * k + 2) := by
        have hd := hdouble (4 * k + 2) (by omega)
        simp only [show 4 * k + 2 + 4 = ((4 * k + 2) + 2) + 2 by omega,
          Nat.fib_add_two]
        omega
      rw [Nat.mul_succ, pow_succ]
      nlinarith

theorem deepPrefixNonsquare_of_cellVariance
    (h : CellVariance (fun X => Nat.log 2 X * 3 / 4) 1) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 3 / 4) (13 / 16) := by
  classical
  rcases h with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  let K : ℝ := 67108864 + Real.sqrt (67108864 * C₀)
  refine ⟨K, fun X => ?_⟩
  by_cases hX0 : X = 0
  · simp [hX0]
  let L := Nat.log 2 X
  let ℓ := L * 3 / 4
  let n := L / 16
  have hLlow : 16 * n ≤ L := by
    dsimp [n]
    have := Nat.div_mul_le_self L 16
    omega
  have hLhigh : L < 16 * (n + 1) := by
    dsimp [n]
    omega
  have hℓlow : 12 * n ≤ ℓ := by
    dsimp [ℓ]
    omega
  have hℓhigh : ℓ ≤ 12 * (n + 1) := by
    dsimp [ℓ]
    omega
  have hXlow : 65536 ^ n ≤ X := by
    calc
      65536 ^ n = 2 ^ (16 * n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLlow
      _ ≤ X := by simpa [L] using Nat.pow_log_le_self 2 hX0
  have hXhigh : X ≤ 65536 * 65536 ^ n := by
    have hlog : X < 2 ^ (L + 1) := by
      simpa [L] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    have hp : 2 ^ (L + 1) ≤ 2 ^ (16 * (n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      X ≤ 2 ^ (L + 1) := Nat.le_of_lt hlog
      _ ≤ 2 ^ (16 * (n + 1)) := hp
      _ = 65536 * 65536 ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have hden : 4096 ^ n ≤ 2 ^ ℓ := by
    calc
      4096 ^ n = 2 ^ (12 * n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓlow
  have hF : Nat.fib (ℓ + 2) ≤ 1024 * 512 ^ n := by
    calc
      Nat.fib (ℓ + 2) ≤ Nat.fib (4 * (3 * (n + 1)) + 2) :=
        Nat.fib_mono (by omega)
      _ ≤ 2 * 8 ^ (3 * (n + 1)) := cellVariance_fib_four_mul_add_two_le _
      _ = 1024 * 512 ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hvariance :
      ∑ k ∈ Finset.range (2 ^ ℓ), ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2 ≤ C₀ * X := by
    apply (hC X).trans
    simpa [C₀] using mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg X)
  have htransfer := prefixFree_count_le_of_variance X ℓ (C₀ * X) hvariance
  have hFR : (Nat.fib (ℓ + 2) : ℝ) ≤ 1024 * (512 : ℝ) ^ n := by
    exact_mod_cast hF
  have hXR : (X : ℝ) ≤ 65536 * (65536 : ℝ) ^ n := by
    exact_mod_cast hXhigh
  have hdenR : (4096 : ℝ) ^ n ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast hden
  have hfirst :
      (Nat.fib (ℓ + 2) : ℝ) * (X / 2 ^ ℓ) ≤ 67108864 * (8192 : ℝ) ^ n := by
    rw [show (Nat.fib (ℓ + 2) : ℝ) * (X / 2 ^ ℓ) =
      ((Nat.fib (ℓ + 2) : ℝ) * X) / 2 ^ ℓ by ring]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)).2
    calc
      (Nat.fib (ℓ + 2) : ℝ) * X ≤
          (1024 * (512 : ℝ) ^ n) * (65536 * (65536 : ℝ) ^ n) :=
        mul_le_mul hFR hXR (Nat.cast_nonneg X) (by positivity)
      _ = 67108864 * ((512 : ℝ) ^ n * 65536 ^ n) := by ring
      _ = 67108864 * (33554432 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ = 67108864 * ((8192 : ℝ) ^ n * 4096 ^ n) := by rw [← mul_pow]; norm_num
      _ = (67108864 * (8192 : ℝ) ^ n) * (4096 : ℝ) ^ n := by ring
      _ ≤ (67108864 * (8192 : ℝ) ^ n) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hdenR (by positivity)
  have hinside :
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * X) ≤
        (67108864 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := by
    calc
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * X) =
          C₀ * ((Nat.fib (ℓ + 2) : ℝ) * X) := by ring
      _ ≤ C₀ * ((1024 * (512 : ℝ) ^ n) * (65536 * (65536 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hFR hXR (Nat.cast_nonneg X) (by positivity)) hC₀0
      _ = (67108864 * C₀) * ((512 : ℝ) ^ n * 65536 ^ n) := by ring
      _ = (67108864 * C₀) * (33554432 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ (67108864 * C₀) * (67108864 : ℝ) ^ n := by
        gcongr
        norm_num
      _ = (67108864 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := by
        simp only [pow_two]
        rw [← mul_pow]
        norm_num
  have hsecond :
      Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * (C₀ * X)) ≤
        Real.sqrt (67108864 * C₀) * (8192 : ℝ) ^ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * X) ≤
          (67108864 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := hinside
      _ = (Real.sqrt (67108864 * C₀) * (8192 : ℝ) ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hC₀0)]
  have hscale : (8192 : ℝ) ^ n ≤ (X : ℝ) ^ (13 / 16 : ℝ) := by
    calc
      (8192 : ℝ) ^ n = (((65536 : ℝ) ^ n) ^ (13 / 16 : ℝ)) := by
        rw [← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ 65536)]
        norm_num
      _ ≤ (X : ℝ) ^ (13 / 16 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hXlow) (by norm_num)
  change (((Finset.range X).filter fun D : ℕ =>
    ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤ K * (X : ℝ) ^ (13 / 16 : ℝ)
  calc
    (((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
        ≤ Nat.fib (ℓ + 2) * (X / 2 ^ ℓ) +
          Real.sqrt (Nat.fib (ℓ + 2) * (C₀ * X)) := htransfer
    _ ≤ 67108864 * (8192 : ℝ) ^ n +
          Real.sqrt (67108864 * C₀) * (8192 : ℝ) ^ n := add_le_add hfirst hsecond
    _ = K * (8192 : ℝ) ^ n := by simp only [K]; ring
    _ ≤ K * (X : ℝ) ^ (13 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left hscale (by simp only [K]; positivity)

end NormalNumbers.BorelClass.SqrtBlock
