/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadComplexityControl
import NormalNumbers.SqrtTwoRoutes.TrioMaskCheck8

/-!
# Twenty-two recurring 8-bit words force a sixth recurring triple in the trio

`six_of_words8`: for **every**
real `x`, if at least `22` distinct `8`-bit words recur in `x` (`22 ≤ #recK x 8`), then one of
`x, 3x, 5x` has at least six recurring triples.

Mechanism.  Suppose each of `x, 3x, 5x` has at most five recurring triples, and enlarge each set
to a five-code mask (`exists_mask`).  Late in the orbit every triple of each stream is in its mask
(`late_allowed`).  At a late start let `u` be the `k`-bit word of `x` and `t` its tail; the
`k`-bit words of `3x` and `5x` are `(3u + ⌊3t⌋) mod 2^k` and `(5u + ⌊5t⌋) mod 2^k` (`qk_mul`), and
`(⌊3t⌋, ⌊5t⌋)` is one of seven pairs (`pair_mem`).  So every late `k`-word of `x`, hence every
recurring one, is admissible for the three masks (`TrioMaskChecker.adm`), and the kernel
certificate `TrioMaskCheck8.check8` bounds the admissible `8`-bit words by `21` for every mask
triple (`words_le`, generic in `k` and the bound).

Numerics (`experiments/trio_masks/mask_count.py`, independent): the maxima `21, 71, 252` at
`k = 8, 12, 16`, attained exactly at `(0x37, 0x5b, 0x37)` and its bit
complement; `TrioMaskCheck8.not_check8_20` is the teeth.  The counts are over admissible finite
words; nothing says `21` is attained by the recurring words of one real.

**Weight.**  A positive, unconditional, fixed-base criterion for every real `x`: enough
recurring `8`-bit diversity in `x` forces six recurring triples somewhere in the trio.  Finite
combinatorics plus carries, no novelty claimed.  For `√2` the hypothesis `22 ≤ #recK √2 8` is
OPEN, so nothing new about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioMaskWords

open NormalNumbers TriplePin TwoFrequency TripleCountFive RecurrentComplexity TrioMaskChecker

/-! ## Bit-set facts for the checker -/

theorem sub_iff (a M : ℕ) : sub a M = true ↔ ∀ i, a.testBit i = true → M.testBit i = true := by
  unfold sub
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and] at hi
    exact (Bool.and_eq_true_iff.mp hi).2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

theorem testBit_triAux (w s i : ℕ) :
    (triAux w s).testBit i = true ↔ ∃ r < s, i = (w >>> r) % 8 := by
  induction s with
  | zero => simp [triAux]
  | succ s ih =>
    simp only [triAux, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨r, hr, rfl⟩ | h)
      · exact ⟨r, by omega, rfl⟩
      · exact ⟨s, by omega, h.symm⟩
    · rintro ⟨r, hr, rfl⟩
      by_cases hrs : r < s
      · exact Or.inl ⟨r, hrs, rfl⟩
      · exact Or.inr (by rw [show r = s by omega])

/-- `sub (tri k w) M`: every internal triple code of `w` is allowed by `M`. -/
theorem sub_tri (k w M : ℕ) :
    sub (tri k w) M = true ↔ ∀ r < k - 2, M.testBit ((w >>> r) % 8) = true := by
  unfold tri
  rw [sub_iff]
  constructor
  · intro h r hr
    exact h _ ((testBit_triAux w _ _).mpr ⟨r, hr, rfl⟩)
  · intro h i hi
    obtain ⟨r, hr, rfl⟩ := (testBit_triAux w _ _).mp hi
    exact h r hr

/-! ## Words, triples and carries -/

/-- An internal triple of the `k`-bit word at `n`. -/
theorem qk_three (y : ℝ) {k r : ℕ} (hr : r < k - 2) (n : ℕ) :
    qk y 3 (n + (k - 3 - r)) = (qk y k n >>> r) % 8 := by
  have e := BadComplexityControl.qk_mid y n (k - 3 - r) 3 r
  rw [show k - 3 - r + 3 + r = k by omega] at e
  rw [e, Nat.shiftRight_eq_div_pow, pow_add, mul_comm, Nat.mod_mul_right_div_self]
  norm_num

/-- The mask `M` allows every recurring triple code of `y`. -/
def Allows (M : ℕ) (y : ℝ) : Prop := ∀ v ∈ recK y 3, M.testBit v = true

/-- Late in the orbit, every internal triple of every `k`-bit word is allowed. -/
theorem late_allowed {M : ℕ} {y : ℝ} (h : Allows M y) (k : ℕ) :
    ∃ N, ∀ n ≥ N, sub (tri k (qk y k n)) M = true := by
  obtain ⟨N, hN⟩ := late_in y 3
  refine ⟨N, fun n hn => (sub_tri k _ M).mpr fun r hr => ?_⟩
  rw [← qk_three y hr n]
  exact h _ (hN _ (by omega))

/-- The `k`-bit word of `x` at `n`, then the tail. -/
theorem pow_orb_split (x : ℝ) (k n : ℕ) :
    (2 : ℝ) ^ k * orb x n = qk x k n + orb x (n + k) := by
  have hq : ((qk x k n : ℕ) : ℝ) = ((⌊(2 : ℝ) ^ k * orb x n⌋ : ℤ) : ℝ) := by
    rw [← qk_cast]; rfl
  have ht : orb x (n + k) = Int.fract ((2 : ℝ) ^ k * orb x n) := by
    unfold orb
    have e : (2 : ℝ) ^ (n + k) * x =
        2 ^ k * Int.fract (2 ^ n * x) + ((2 ^ k * ⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) := by
      rw [Int.fract, pow_add]; push_cast; ring
    rw [e, Int.fract_add_intCast]
  rw [hq, ht]
  exact (Int.floor_add_fract _).symm

/-- **The carry relation**: the `k`-bit word of `m x` is `(m u + ⌊m t⌋) mod 2^k`. -/
theorem qk_mul (m : ℕ) (x : ℝ) (k n : ℕ) :
    qk ((m : ℝ) * x) k n = (m * qk x k n + ⌊(m : ℝ) * orb x (n + k)⌋₊) % 2 ^ k := by
  have hsplit := pow_orb_split x k n
  set u := qk x k n
  set t := orb x (n + k)
  have ht0 : 0 ≤ t := WindowedBlock.orb_nonneg x _
  have ht1 : t < 1 := WindowedBlock.orb_lt_one x _
  set i := ⌊(m : ℝ) * t⌋₊
  have hi0 : (i : ℝ) ≤ m * t := Nat.floor_le (by positivity)
  have hi1 : (m : ℝ) * t < i + 1 := Nat.lt_floor_add_one _
  set r := (m * u + i) % 2 ^ k
  set q := (m * u + i) / 2 ^ k
  have hdm : 2 ^ k * q + r = m * u + i := Nat.div_add_mod _ _
  have hr : r < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hr1 : (r : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hr
  have hdmr : (2 : ℝ) ^ k * q + r = m * u + i := by exact_mod_cast hdm
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have horb : orb ((m : ℝ) * x) n = (r + (m * t - i)) / 2 ^ k := by
    rw [WindowedBlock.orb_mul]
    have e : (m : ℝ) * orb x n = ((q : ℕ) : ℝ) + (r + (m * t - i)) / 2 ^ k := by
      have ho : orb x n = (u + t) / 2 ^ k := by field_simp; linarith [hsplit]
      rw [ho]; field_simp; linarith [hdmr]
    rw [e, add_comm, Int.fract_add_natCast, Int.fract_eq_self]
    constructor
    · apply div_nonneg _ hK.le; linarith
    · rw [div_lt_one hK]; linarith
  unfold qk
  rw [horb, mul_div_cancel₀ _ hK.ne']
  have hf : ⌊(r : ℝ) + (m * t - i)⌋ = (r : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [hf, Int.toNat_natCast]

/-- The carry pair `(⌊3t⌋, ⌊5t⌋)` is one of the seven. -/
theorem pair_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (⌊(3 : ℝ) * t⌋₊, ⌊(5 : ℝ) * t⌋₊) ∈ pairs := by
  set l := ⌊(15 : ℝ) * t⌋₊ with hl
  have hl15 : l < 15 := by
    rw [hl, Nat.floor_lt (by positivity)]; push_cast; linarith
  have h3 : ⌊(3 : ℝ) * t⌋₊ = l / 5 := by
    rw [hl, ← Nat.floor_div_natCast]; congr 1; push_cast; ring
  have h5 : ⌊(5 : ℝ) * t⌋₊ = l / 3 := by
    rw [hl, ← Nat.floor_div_natCast]; congr 1; push_cast; ring
  rw [h3, h5]
  clear_value l
  interval_cases l <;> decide

/-! ## Masks -/

/-- Every set of at most five triple codes lies in a five-code mask. -/
theorem exists_mask_of_subset : ∀ S ∈ (Finset.range 8).powerset, S.card ≤ 5 →
    ∃ M ∈ five, ∀ v ∈ S, M.testBit v = true := by
  decide +kernel

theorem exists_mask {y : ℝ} (h : (recK y 3).card ≤ 5) : ∃ M ∈ five, Allows M y := by
  have hS : recK y 3 ∈ (Finset.range 8).powerset := by
    rw [Finset.mem_powerset]
    intro v hv
    exact Finset.mem_range.mpr (by simpa using (mem_recK.mp hv).1)
  exact exists_mask_of_subset _ hS h

/-! ## The implication -/

theorem filter_staged (k M₁ M₃ M₅ : ℕ) (l : List ℕ) :
    l.filter (adm k M₁ M₃ M₅) = ((l.filter (stage1 k M₁)).filter (stage3 k M₃)).filter
      (adm k M₁ M₃ M₅) := by
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro u _
  cases h : adm k M₁ M₃ M₅ u
  · simp
  · unfold adm at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h3 : stage3 k M₃ u = true := by
      unfold stage3
      obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp h2
      exact List.any_eq_true.mpr ⟨p, hp, (Bool.and_eq_true_iff.mp hp').1⟩
    simp [stage1, h1, h3]

/-- The certificate bounds every admissible count. -/
theorem count_le {k B : ℕ} (hc : check k B = true) {M₁ M₃ M₅ : ℕ} (h₁ : M₁ ∈ five)
    (h₃ : M₃ ∈ five) (h₅ : M₅ ∈ five) :
    ((List.range (2 ^ k)).filter (adm k M₁ M₃ M₅)).length ≤ B := by
  unfold check at hc
  have c1 := List.all_eq_true.mp hc M₁ h₁
  unfold checkAt checkU1 at c1
  have c3 := List.all_eq_true.mp c1 M₃ h₃
  unfold checkU at c3
  have c5 := List.all_eq_true.mp c3 M₅ h₅
  rw [filter_staged]
  exact Nat.le_of_ble_eq_true c5

/-- **Generic bound**: if each of `x, 3x, 5x` has at most five recurring triple codes and the
certificate `check k B` holds, at most `B` distinct `k`-bit words recur in `x`. -/
theorem words_le {k B : ℕ} (hc : check k B = true) (x : ℝ) (h₁ : (recK x 3).card ≤ 5)
    (h₃ : (recK ((3 : ℕ) * x) 3).card ≤ 5) (h₅ : (recK ((5 : ℕ) * x) 3).card ≤ 5) :
    (recK x k).card ≤ B := by
  classical
  obtain ⟨M₁, hM₁, a₁⟩ := exists_mask h₁
  obtain ⟨M₃, hM₃, a₃⟩ := exists_mask h₃
  obtain ⟨M₅, hM₅, a₅⟩ := exists_mask h₅
  obtain ⟨N₁, l₁⟩ := late_allowed a₁ k
  obtain ⟨N₃, l₃⟩ := late_allowed a₃ k
  obtain ⟨N₅, l₅⟩ := late_allowed a₅ k
  have hsub : recK x k ⊆ ((List.range (2 ^ k)).filter (adm k M₁ M₃ M₅)).toFinset := by
    intro v hv
    obtain ⟨hv2, hrec⟩ := mem_recK.mp hv
    obtain ⟨n, hn, rfl⟩ := hrec (N₁ + N₃ + N₅)
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_range.mpr hv2, ?_⟩
    have p := pair_mem (WindowedBlock.orb_nonneg x (n + k)) (WindowedBlock.orb_lt_one x (n + k))
    unfold adm
    rw [Bool.and_eq_true_iff]
    refine ⟨l₁ n (by omega), List.any_eq_true.mpr ⟨_, p, ?_⟩⟩
    have e3 := qk_mul 3 x k n
    have e5 := qk_mul 5 x k n
    push_cast at e3 e5
    rw [Bool.and_eq_true_iff]
    constructor
    · have := l₃ n (by omega); push_cast at this; rw [e3] at this; exact this
    · have := l₅ n (by omega); push_cast at this; rw [e5] at this; exact this
  calc (recK x k).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := List.toFinset_card_le _
    _ ≤ B := count_le hc hM₁ hM₃ hM₅

/-! ## Recurrent triple codes versus recurrent triples -/

theorem qk_three_digits (y : ℝ) (n : ℕ) :
    qk y 3 n = 4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) := by
  have h := EightBridge.floor_pow_orb y n 3
  rw [← qk_cast] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  omega

/-- The triple of a code `v < 8`. -/
def word3 (v : ℕ) : List ℕ := [v / 4 % 2, v / 2 % 2, v % 2]

theorem recK_three_le (y : ℝ) : (recK y 3).card ≤ (recTriples y).card := by
  classical
  apply Finset.card_le_card_of_injOn word3
  · intro v hv
    obtain ⟨hv8, hrec⟩ := mem_recK.mp (Finset.mem_coe.mp hv)
    refine Finset.mem_coe.mpr (mem_recTriples.mpr ⟨?_, fun N => ?_⟩)
    · have : v < 8 := by simpa using hv8
      interval_cases v <;> decide
    · obtain ⟨n, hn, he⟩ := hrec N
      refine ⟨n, hn, (occursAt_triple_iff y _ _ _ n).mpr ?_⟩
      have e := qk_three_digits y n
      have d0 := dg_le y n
      have d1 := dg_le y (n + 1)
      have d2 := dg_le y (n + 2)
      exact ⟨by omega, by omega, by omega⟩
  · intro v hv v' hv' he
    have h8 : v < 8 := by simpa using (mem_recK.mp (Finset.mem_coe.mp hv)).1
    have h8' : v' < 8 := by simpa using (mem_recK.mp (Finset.mem_coe.mp hv')).1
    simp only [word3, List.cons.injEq, and_true] at he
    omega

/-! ## The criterion -/

/-- **Twenty-two recurring `8`-bit words force a sixth recurring triple**: for every real `x`,
if at least `22` distinct `8`-bit words recur in `x`, some `m ∈ {1, 3, 5}` has at least six
recurring triples in `m x`.  Nothing about `√2` (the hypothesis is open there). -/
theorem six_of_words8 (x : ℝ) (h : 22 ≤ (recK x 8).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card := by
  by_contra hno
  push Not at hno
  have h1 := hno 1 (by simp)
  have h3 := hno 3 (by simp)
  have h5 := hno 5 (by simp)
  have k1 : (recK x 3).card ≤ 5 := by
    have := recK_three_le ((1 : ℕ) * x); simp only [Nat.cast_one, one_mul] at this h1 ⊢; omega
  have k3 : (recK ((3 : ℕ) * x) 3).card ≤ 5 := by
    have := recK_three_le ((3 : ℕ) * x); omega
  have k5 : (recK ((5 : ℕ) * x) 3).card ≤ 5 := by
    have := recK_three_le ((5 : ℕ) * x); omega
  have := words_le TrioMaskCheck8.check8 x k1 k3 k5
  omega

/-- The `√2` premise of the criterion: at least `22` distinct `8`-bit words recur in `√2`.  Not
proved here (open). -/
def SqrtTwoWords8 : Prop := 22 ≤ (recK (Real.sqrt 2) 8).card

/-- The `√2` instance: `SqrtTwoWords8` gives six recurring triples in `√2`, `3√2` or `5√2`. -/
theorem sqrtTwo_six_of_words8 (h : SqrtTwoWords8) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * Real.sqrt 2)).card :=
  six_of_words8 _ h

end NormalNumbers.SqrtTwoRoutes.TrioMaskWords
