/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskWords
import NormalNumbers.SqrtTwoRoutes.TripleCountSixIff

/-!
# Recurring-word thresholds for six triples, from the six avoidance lists

`TripleCountSixIff.six_iff_lists`: an
irrational `x` whose trio `x, 3x, 5x` has no stream with six recurring triples eventually avoids
one of the lists `A, B, C, A', B', C'`.  Then every recurring `k`-bit word of `x` avoids that list
internally, so `#recK x k` is at most the size of the list's finite language.

* `recK_le_gen` (**generic language count**, every real `y`, every finite list `L` of binary
  words): if no word of `L` recurs in `y`, then `#recK y k ≤ |genL L k|`, where `genL L k` lists
  the `k`-bit words avoiding `L`, generated one bit at a time (`mem_genL`: complete).
* `six_of_words`: for irrational `x`, if every list's `k`-bit language has at most `B` words
  (a small `decide +kernel` certificate) and `B < #recK x k`, some `m ∈ {1, 3, 5}` has at least
  six recurring triples in `m x`.
* Instances: thresholds `8, 9, 11, 20, 70, 251` recurring words of `4, 5, 6, 8, 12, 16` bits
  (`six_of_words4`, ..., `six_of_words16`).  Teeth: each bound minus one fails the certificate.

The language sizes (`experiments/trio_masks/language_count.py`, independent, brute force through
`k = 12`) are, in order `A / B / C` (complements equal): `5/5/7, 7/6/8, 10/7/9, 19/11/12,
69/24/21, 250/53/37` at `k = 4, 5, 6, 8, 12, 16`.

**Weight.**  Sharper than `TrioMaskWords.six_of_words8` (`22`) but only for irrational `x`; the
counts are sizes of finite languages, and whether one irrational attains them (sharpness) is a
separate statement.  Nothing new about `√2`: the hypotheses (e.g. `20 ≤ #recK √2 8`) are not proved
here.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioLanguageWords

open NormalNumbers TriplePin TwoFrequency TripleCountFive RecurrentComplexity
  TripleCountSixIff

/-! ## Words of a number and their occurrences -/

/-- The word `w` sits at position `s` of the `k`-bit word `v` (bits most significant first). -/
def occAt (k v : ℕ) (w : List ℕ) (s : ℕ) : Bool :=
  (List.range w.length).all fun j => (v >>> (k - 1 - (s + j))) % 2 == w.getD j 0

/-- No word of `L` ends at the last position of the `k`-bit word `v`. -/
def endOK (k : ℕ) (L : List (List ℕ)) (v : ℕ) : Bool :=
  L.all fun w => decide (k < w.length) || !occAt k v w (k - w.length)

/-- The `k`-bit words avoiding `L`, generated one bit at a time (`mem_genL`). -/
def genL (L : List (List ℕ)) : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (genL L j).flatMap fun v => [2 * v, 2 * v + 1].filter (endOK (j + 1) L)

/-- The `k`-bit word `v` avoids `L` at every position. -/
def Avoids (k : ℕ) (L : List (List ℕ)) (v : ℕ) : Prop :=
  ∀ w ∈ L, ∀ s, s + w.length ≤ k → occAt k v w s = false

theorem occAt_half {j v s : ℕ} {w : List ℕ} (h : s + w.length ≤ j) :
    occAt j (v / 2) w s = occAt (j + 1) v w s := by
  unfold occAt
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  have e : (v / 2) >>> (j - 1 - (s + i)) = v >>> (j + 1 - 1 - (s + i)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ',
      show j - 1 - (s + i) + 1 = j + 1 - 1 - (s + i) by omega]
  rw [e]

/-- **The generator is complete.** -/
theorem mem_genL (L : List (List ℕ)) : ∀ k v, v < 2 ^ k → Avoids k L v → v ∈ genL L k := by
  intro k
  induction k with
  | zero =>
    intro v hv _
    simp only [pow_zero] at hv
    simp [genL, show v = 0 by omega]
  | succ j ih =>
    intro v hv hav
    have hu : v / 2 < 2 ^ j := by rw [pow_succ] at hv; omega
    have hu' : v / 2 ∈ genL L j := ih _ hu fun w hw s hs => by
      rw [occAt_half hs]; exact hav w hw s (by omega)
    simp only [genL, List.mem_flatMap]
    refine ⟨v / 2, hu', ?_⟩
    rw [List.mem_filter]
    refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
    unfold endOK
    rw [List.all_eq_true]
    intro w hw
    by_cases hlen : j + 1 < w.length
    · simp [hlen]
    · rw [hav w hw _ (by omega)]
      simp

/-! ## From recurring words to the language -/

theorem qk_one (y : ℝ) (m : ℕ) : qk y 1 m = dg y m := by
  have h := EightBridge.floor_pow_orb y m 1
  rw [← qk_cast] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  omega

/-- Bit `p` (most significant first) of the `k`-bit word at `n` is digit `n + p`. -/
theorem bit_qk (y : ℝ) {k p : ℕ} (hp : p < k) (n : ℕ) :
    (qk y k n >>> (k - 1 - p)) % 2 = dg y (n + p) := by
  have e := BadComplexityControl.qk_mid y n p 1 (k - 1 - p)
  rw [show p + 1 + (k - 1 - p) = k by omega] at e
  rw [← qk_one, e, Nat.shiftRight_eq_div_pow, pow_add, mul_comm, Nat.mod_mul_right_div_self]
  norm_num

theorem occurs_of_occAt {y : ℝ} {k n s : ℕ} {w : List ℕ} (hs : s + w.length ≤ k)
    (h : occAt k (qk y k n) w s = true) : OccursAt 2 y w (n + s) := by
  unfold occAt at h
  rw [List.all_eq_true] at h
  intro j hj
  have e := h j (List.mem_range.mpr hj)
  rw [beq_iff_eq, bit_qk y (by omega), List.getD_eq_getElem _ _ hj] at e
  rw [← e, Nat.add_assoc]
  rfl

/-- Late `k`-bit words avoid every non-recurring list. -/
theorem late_avoids_words {y : ℝ} {L : List (List ℕ)} (hav : ∀ w ∈ L, ¬ Recurs y w) (k : ℕ) :
    ∃ N, ∀ n ≥ N, Avoids k L (qk y k n) := by
  have h : ∀ w, ∃ N, w ∈ L → ∀ n ≥ N, ¬ OccursAt 2 y w n := by
    intro w
    by_cases hw : w ∈ L
    · have := hav w hw
      unfold Recurs at this
      push Not at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, fun _ n hn => hN n hn⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose Nf hNf using h
  refine ⟨(L.map Nf).sum, fun n hn w hw s hs => ?_⟩
  cases ho : occAt k (qk y k n) w s
  · rfl
  · exfalso
    have hle : Nf w ≤ (L.map Nf).sum := List.le_sum_of_mem (List.mem_map_of_mem hw)
    exact hNf w hw (n + s) (by omega) (occurs_of_occAt hs ho)

/-- **The generic language count**: if no word of `L` recurs in `y`, at most `|genL L k|`
distinct `k`-bit words recur in `y`.  Every real `y`, every finite list `L`. -/
theorem recK_le_gen (y : ℝ) {L : List (List ℕ)} (hav : ∀ w ∈ L, ¬ Recurs y w) (k : ℕ) :
    (recK y k).card ≤ (genL L k).length := by
  classical
  obtain ⟨N, hN⟩ := late_avoids_words hav k
  have hsub : recK y k ⊆ (genL L k).toFinset := by
    intro v hv
    obtain ⟨hv2, hrec⟩ := mem_recK.mp hv
    obtain ⟨n, hn, rfl⟩ := hrec N
    exact List.mem_toFinset.mpr (mem_genL L k _ hv2 (hN n hn))
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-! ## The criterion -/

/-- The certificate: every list's `k`-bit language has at most `B` words. -/
def langOK (k B : ℕ) : Bool := sixLists.all fun L => Nat.ble (genL L k).length B

/-- **Recurring words force six triples** (irrational `x`): if `langOK k B` and more than `B`
distinct `k`-bit words recur in `x`, some `m ∈ {1, 3, 5}` has at least six recurring triples. -/
theorem six_of_words (x : ℝ) (hx : Irrational x) {k B : ℕ} (hc : langOK k B = true)
    (h : B < (recK x k).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card := by
  by_contra hno
  have hl := mt (six_iff_lists x hx).mpr hno
  push Not at hl
  obtain ⟨L, hL, hav⟩ := hl
  have h1 := recK_le_gen x hav k
  have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hc L hL)
  omega

theorem lang4 : langOK 4 7 = true := by decide +kernel
theorem lang5 : langOK 5 8 = true := by decide +kernel
theorem lang6 : langOK 6 10 = true := by decide +kernel
theorem lang8 : langOK 8 19 = true := by decide +kernel
theorem lang12 : langOK 12 69 = true := by decide +kernel
theorem lang16 : langOK 16 250 = true := by decide +kernel

/-- Teeth: no bound one smaller passes. -/
theorem lang_teeth : langOK 4 6 = false ∧ langOK 5 7 = false ∧ langOK 6 9 = false ∧
    langOK 8 18 = false ∧ langOK 12 68 = false ∧ langOK 16 249 = false := by
  decide +kernel

/-- **Eight recurring `4`-bit words** force six recurring triples in `x, 3x` or `5x`. -/
theorem six_of_words4 (x : ℝ) (hx : Irrational x) (h : 8 ≤ (recK x 4).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang4 h

/-- **Nine recurring `5`-bit words** suffice. -/
theorem six_of_words5 (x : ℝ) (hx : Irrational x) (h : 9 ≤ (recK x 5).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang5 h

/-- **Eleven recurring `6`-bit words** suffice. -/
theorem six_of_words6 (x : ℝ) (hx : Irrational x) (h : 11 ≤ (recK x 6).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang6 h

/-- **Twenty recurring `8`-bit words** suffice (irrational `x`; compare `TrioMaskWords`' `22` for
every real). -/
theorem six_of_words8 (x : ℝ) (hx : Irrational x) (h : 20 ≤ (recK x 8).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang8 h

/-- **Seventy recurring `12`-bit words** suffice. -/
theorem six_of_words12 (x : ℝ) (hx : Irrational x) (h : 70 ≤ (recK x 12).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang12 h

/-- **251 recurring `16`-bit words** suffice. -/
theorem six_of_words16 (x : ℝ) (hx : Irrational x) (h : 251 ≤ (recK x 16).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * x)).card :=
  six_of_words x hx lang16 h

end NormalNumbers.SqrtTwoRoutes.TrioLanguageWords
