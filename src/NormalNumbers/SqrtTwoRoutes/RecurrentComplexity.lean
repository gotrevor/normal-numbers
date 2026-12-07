/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairQuads

/-!
# Recurrent factor complexity grows strictly for irrationals

A `k`-bit word *recurs* in `z` if it occurs at arbitrarily late positions of the binary digits of
`frac z`.  `qk z k n = ⌊2^k · frac(2^n z)⌋` is the `k`-bit word at `n`, and `recK z k` the set of
recurrent values (`recK_four`: at `k = 4` this is `PairQuads.recQuads`).

* **`card_lt`**: for irrational `z` and `k ≥ 2`, `#recK z k < #recK z (k + 1)`.
* **`card_add`**: hence `#recK z k + j ≤ #recK z (k + j)`.

Proof: the prefix map `w ↦ w / 2` sends recurrent `(k+1)`-words onto recurrent `k`-words
(`prefix_mem`, `ext_mem`: a recurrent word has a recurrent one-bit extension, by pigeonhole), so
`#recK z k ≤ #recK z (k + 1)`.  If equal, the prefix map is injective on recurrent words, so late
in the orbit the current `k`-word determines the next one (`qk_shift`), the `k`-word sequence is
eventually periodic (`PowThreeCert.eventually_periodic_of_det`), and it is the cell itinerary of
`z` at level `2^k` (`cellQ_eq`), so `z` is rational (`not_irrational_of_cell_periodic`).

This is the recurrent-factor form of the classical Morse-Hedlund step (no novelty claimed).
-/

namespace NormalNumbers.SqrtTwoRoutes.RecurrentComplexity

open NormalNumbers TriplePin TwoFrequency WindowedBlock PowThreeBridge EightBridge

/-- The `k`-bit word of `z` at digit `n`, as a number. -/
noncomputable def qk (z : ℝ) (k n : ℕ) : ℕ := (⌊(2 : ℝ) ^ k * orb z n⌋).toNat

/-- The `k`-bit word value `v` recurs in `z`. -/
def RecK (z : ℝ) (k v : ℕ) : Prop := ∀ N, ∃ n ≥ N, qk z k n = v

/-- The recurrent `k`-bit word values of `z`. -/
noncomputable def recK (z : ℝ) (k : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2 ^ k)).filter (RecK z k)

theorem mem_recK {z : ℝ} {k v : ℕ} : v ∈ recK z k ↔ v < 2 ^ k ∧ RecK z k v := by
  classical
  unfold recK
  simp only [Finset.mem_filter, Finset.mem_range]

theorem qk_cast (z : ℝ) (k n : ℕ) : ((qk z k n : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * orb z n⌋ :=
  Int.toNat_of_nonneg (floor_pow_nonneg z n k)

theorem qk_lt (z : ℝ) (k n : ℕ) : qk z k n < 2 ^ k := by
  have h := floor_pow_lt z n k
  rw [← qk_cast] at h
  exact_mod_cast h

/-- The prefix of the `(k+1)`-word is the `k`-word. -/
theorem qk_prefix (z : ℝ) (k n : ℕ) : qk z (k + 1) n / 2 = qk z k n := by
  have e := floor_pow_split z n k 1
  rw [← qk_cast z (k + 1) n, ← qk_cast z k n] at e
  have h1 := floor_pow_nonneg z (n + k) 1
  have h2 := floor_pow_lt z (n + k) 1
  simp only [pow_one] at e h1 h2
  omega

/-- The next `k`-word is the suffix of the `(k+1)`-word. -/
theorem qk_shift (z : ℝ) (k n : ℕ) : qk z k (n + 1) = qk z (k + 1) n % 2 ^ k := by
  have e := floor_pow_split z n 1 k
  rw [show 1 + k = k + 1 by omega, ← qk_cast z (k + 1) n, ← qk_cast z k (n + 1)] at e
  have h1 := floor_pow_nonneg z n 1
  have hl := qk_lt z k (n + 1)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h1
  rw [ht] at e
  have e' : qk z (k + 1) n = 2 ^ k * t + qk z k (n + 1) := by exact_mod_cast e
  rw [e', show 2 ^ k * t + qk z k (n + 1) = qk z k (n + 1) + 2 ^ k * t by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- The level-`2^k` cell itinerary is the `k`-word sequence. -/
theorem cellQ_eq (z : ℝ) (k n : ℕ) : cellQ (2 ^ k) z n = qk z k n := by
  unfold cellQ qk
  rw [Int.floor_toNat]
  push_cast
  rfl

theorem not_recK {z : ℝ} {k v : ℕ} (h : ¬ RecK z k v) : ∃ N, ∀ n ≥ N, qk z k n ≠ v := by
  unfold RecK at h
  push Not at h
  exact h

/-- **Late words are recurrent.** -/
theorem late_in (z : ℝ) (k : ℕ) : ∃ N, ∀ n ≥ N, qk z k n ∈ recK z k := by
  classical
  have h : ∀ v ∈ Finset.range (2 ^ k), ∃ N, ∀ n ≥ N, qk z k n = v → v ∈ recK z k := by
    intro v hv
    by_cases hr : RecK z k v
    · exact ⟨0, fun _ _ _ => mem_recK.mpr ⟨Finset.mem_range.mp hv, hr⟩⟩
    · obtain ⟨N, hN⟩ := not_recK hr
      exact ⟨N, fun n hn he => absurd he (hN n hn)⟩
  choose! Nf hNf using h
  refine ⟨(Finset.range (2 ^ k)).sup Nf, fun n hn => ?_⟩
  have hv : qk z k n ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (qk_lt z k n)
  exact hNf _ hv n (le_trans (Finset.le_sup hv) hn) rfl

/-- The prefix of a recurrent word recurs. -/
theorem prefix_mem {z : ℝ} {k w : ℕ} (hw : w ∈ recK z (k + 1)) : w / 2 ∈ recK z k := by
  obtain ⟨hlt, hr⟩ := mem_recK.mp hw
  refine mem_recK.mpr ⟨by rw [pow_succ] at hlt; omega, fun N => ?_⟩
  obtain ⟨n, hn, e⟩ := hr N
  exact ⟨n, hn, by rw [← qk_prefix, e]⟩

/-- A recurrent word has a recurrent one-bit extension. -/
theorem ext_mem {z : ℝ} {k v : ℕ} (hv : v ∈ recK z k) : ∃ w ∈ recK z (k + 1), w / 2 = v := by
  obtain ⟨hlt, hr⟩ := mem_recK.mp hv
  by_contra hno
  push Not at hno
  have n0 : ¬ RecK z (k + 1) (2 * v) := fun h =>
    hno _ (mem_recK.mpr ⟨by rw [pow_succ]; omega, h⟩) (by omega)
  have n1 : ¬ RecK z (k + 1) (2 * v + 1) := fun h =>
    hno _ (mem_recK.mpr ⟨by rw [pow_succ]; omega, h⟩) (by omega)
  obtain ⟨N0, h0⟩ := not_recK n0
  obtain ⟨N1, h1⟩ := not_recK n1
  obtain ⟨n, hn, e⟩ := hr (N0 + N1)
  have hp := qk_prefix z k n
  rw [e] at hp
  rcases (by omega : qk z (k + 1) n = 2 * v ∨ qk z (k + 1) n = 2 * v + 1) with t | t
  · exact h0 n (by omega) t
  · exact h1 n (by omega) t

theorem image_eq (z : ℝ) (k : ℕ) : (recK z (k + 1)).image (· / 2) = recK z k := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact prefix_mem hw
  · intro hv; exact ext_mem hv

theorem card_le (z : ℝ) (k : ℕ) : (recK z k).card ≤ (recK z (k + 1)).card := by
  rw [← image_eq z k]
  exact Finset.card_image_le

/-- **Strict growth.**  For irrational `z` and `k ≥ 2`, there are strictly more recurrent
`(k+1)`-words than recurrent `k`-words. -/
theorem card_lt {z : ℝ} (hz : Irrational z) {k : ℕ} (hk : 2 ≤ k) :
    (recK z k).card < (recK z (k + 1)).card := by
  by_contra hno
  have heq : ((recK z (k + 1)).image (· / 2)).card = (recK z (k + 1)).card := by
    rw [image_eq]; have := card_le z k; omega
  have hinj := Finset.card_image_iff.mp heq
  obtain ⟨N1, hN1⟩ := late_in z (k + 1)
  have hdet : ∀ n ≥ N1, ∀ n' ≥ N1, qk z k n = qk z k n' → qk z k (n + 1) = qk z k (n' + 1) := by
    intro n hn n' hn' he
    rw [qk_shift, qk_shift]
    have := hinj (hN1 n hn) (hN1 n' hn') (by
      show qk z (k + 1) n / 2 = qk z (k + 1) n' / 2
      rw [qk_prefix, qk_prefix, he])
    rw [this]
  obtain ⟨a, p, hp, hper⟩ := PowThreeCert.eventually_periodic_of_det (q := 2 ^ k) (N := N1)
    (fun n _ => qk_lt z k n) hdet
  refine not_irrational_of_cell_periodic (Q := 2 ^ k) (a := a) ?_ hp (fun n hn => ?_) hz
  · calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  · rw [cellQ_eq, cellQ_eq]; exact hper n hn

/-- **Linear growth**: `#recK z k + j ≤ #recK z (k + j)` for irrational `z`, `k ≥ 2`. -/
theorem card_add {z : ℝ} (hz : Irrational z) {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (recK z k).card + j ≤ (recK z (k + j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := card_lt hz (k := k + j) (by omega)
    rw [show k + (j + 1) = k + j + 1 by omega]
    omega

/-- The suffix of a recurrent word recurs. -/
theorem suffix_mem {z : ℝ} {k w : ℕ} (hw : w ∈ recK z (k + 1)) : w % 2 ^ k ∈ recK z k := by
  obtain ⟨hlt, hr⟩ := mem_recK.mp hw
  refine mem_recK.mpr ⟨Nat.mod_lt _ (by positivity), fun N => ?_⟩
  obtain ⟨n, hn, e⟩ := hr N
  exact ⟨n + 1, by omega, by rw [qk_shift, e]⟩

/-- A recurrent word has a recurrent one-bit LEFT extension. -/
theorem lext_mem {z : ℝ} {k v : ℕ} (hv : v ∈ recK z k) :
    ∃ w ∈ recK z (k + 1), w % 2 ^ k = v := by
  obtain ⟨hlt, hr⟩ := mem_recK.mp hv
  by_contra hno
  push Not at hno
  have hp : (0 : ℕ) < 2 ^ k := by positivity
  have n0 : ¬ RecK z (k + 1) v := fun h =>
    hno _ (mem_recK.mpr ⟨by rw [pow_succ]; omega, h⟩) (Nat.mod_eq_of_lt hlt)
  have n1 : ¬ RecK z (k + 1) (2 ^ k + v) := fun h =>
    hno _ (mem_recK.mpr ⟨by rw [pow_succ]; omega, h⟩)
      (by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt])
  obtain ⟨N0, h0⟩ := not_recK n0
  obtain ⟨N1, h1⟩ := not_recK n1
  obtain ⟨n, hn, e⟩ := hr (N0 + N1 + 1)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hs := qk_shift z k j
  have hl := qk_lt z (k + 1) j
  rw [pow_succ] at hl
  rw [e] at hs
  have hd := Nat.div_add_mod (qk z (k + 1) j) (2 ^ k)
  have hq : qk z (k + 1) j / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  generalize qk z (k + 1) j / 2 ^ k = q at hq hd
  rcases (by omega : q = 0 ∨ q = 1) with h | h
  · rw [h, mul_zero, zero_add] at hd
    exact h0 j (by omega) (by omega)
  · rw [h, mul_one] at hd
    exact h1 j (by omega) (by omega)

/-- Heads and tails of the recurrent `(k+1)`-words are both the recurrent `k`-words. -/
theorem heads_eq (z : ℝ) (k : ℕ) : (recK z (k + 1)).image (· % 2 ^ k) = recK z k := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact suffix_mem hw
  · intro hv; exact lext_mem hv

/-- **Exact `w`-bit words from level-`Q` cells.**  If `2^w m k = Q`, the `w`-bit word of `m y` at
`n` is `c n / k mod 2^w`. -/
theorem qk_cell (y : ℝ) {w m k Q : ℕ} (hk : 0 < k) (hmk : 2 ^ w * m * k = Q) (n : ℕ) :
    qk ((m : ℝ) * y) w n = cellQ Q y n / k % 2 ^ w := by
  have h3 := qk_cast ((m : ℝ) * y) w n
  rw [WindowedBlock.orb_mul, EightBridge.floor_pow_fract] at h3
  have hb := cellQ_bounds Q y n
  set c := cellQ Q y n
  set t := orb y n
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmkr : (2 : ℝ) ^ w * m * k = Q := by exact_mod_cast hmk
  have e16 : (2 : ℝ) ^ w * ((m : ℝ) * t) = Q * t / k := by
    rw [eq_div_iff hkr.ne', ← hmkr]; ring
  have hq' := Nat.div_mul_le_self c k
  have hq2' : c + 1 ≤ (c / k + 1) * k := by
    have := Nat.lt_mul_div_succ c hk; rw [mul_comm]; omega
  generalize c / k = q at hq' hq2' ⊢
  have hq : (q : ℝ) * k ≤ c := by exact_mod_cast hq'
  have hq2 : (c : ℝ) + 1 ≤ ((q : ℝ) + 1) * k := by exact_mod_cast hq2'
  have hfl : ⌊(2 : ℝ) ^ w * ((m : ℝ) * t)⌋ = ((q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, e16, le_div_iff₀ hkr, div_lt_iff₀ hkr, Int.cast_natCast]
    constructor <;> nlinarith
  rw [hfl] at h3
  have : ((q % 2 ^ w : ℕ) : ℤ) = ((q : ℕ) : ℤ) % 2 ^ w := by push_cast; rfl
  omega

/-- At width four, `recK` is `PairQuads.recQuads`. -/
theorem recK_four (z : ℝ) : recK z 4 = PairQuads.recQuads z := by
  ext v
  rw [mem_recK, PairQuads.mem_recQuads]
  rfl

end NormalNumbers.SqrtTwoRoutes.RecurrentComplexity
