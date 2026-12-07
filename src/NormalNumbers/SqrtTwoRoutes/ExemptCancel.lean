/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ProtectedSlackPair

/-!
# Exempt-block cancellation: beating the general obstruction with every block character exempt

At code width
`K = k + s` (`k = m + h` minimal) the characters a width-`k` premise plus a lag input leave
uncontrolled are those whose index set contains a full window of `k` consecutive positions.
Exempt them ALL, and ask for a weighted set of all-carry direct codes on which every exempt
character cancels.

* `code_mult_m`, `FMm`, `occ_le_FMm`: `MultPhase.code_mult` / `FM` / `occ_le_FM` at any
  target width `m` (the five-bit proofs with `5 ↦ m`).
* `occ_sum_le`: occurrences of DISTINCT sending codes are disjoint, so they sum to at most `F_W`.
* **`cancel_lower`** (any real `z`): if every `v ∈ C` is an all-carry code for `W`, weights
  `λ_v ≤ Λ`, and `Σ_v λ_v χ_t(v) = 0` for every `t ∈ E`, then
  `(Σ λ) (N - P_E(z, N)) ≤ 2^K Λ F_W(N)`, where `P_E` sums `|S_t|` over nonempty `t ⊆ range K`
  outside `E`.
* **`hole_freq`** (every word, via `ProtectedSlackPair.protected_pair`): the two codes
  `v`, `v + 2^s` differ only at position `k - 1`, so every character THROUGH `k - 1` cancels
  (`hole_cancel`), and `block_through` shows every block character is among them.  Any real `z`:
  `2 (N - P_hole) ≤ 2^K F_W(M z)`, `P_hole` = nonempty characters of `range K` avoiding
  position `k - 1`.  `hole_freq_h`: the slack `s = h` works for every odd `M < 2^h`, every
  `m ≥ 1`, every word.
* `seven_cert` (kernel): a smaller slack for one word: `M = 7`, `m = 9`, `W = 398` (the
  `MultObstruction` word at `ℓ = 6`), `K = 13`, `E = {[0,12), [1,13), [0,13)}`: the codes
  `6762`, `7932` have opposite signs on all three block characters (the generic pair needs
  `s = 3` there).  `seven_freq`: `2 N - 2 P_E ≤ 2^13 F_398`.
* **`periodic_hole_large`**: for `s ≥ 1` the premise contains the lag-`k` pair `{0, k}`
  (`lag_pair_mem`), whose moment is exactly `N` on any `k`-periodic stream (`periodic_lag`), so
  `P_hole ≥ N` for every `k`-periodic `z`: the premise excludes the odd periodic ensemble.
* Teeth `three_slack_one_fails` (kernel): at `M = 3`, `W = 38`, `K = 9` no two direct codes are
  opposite on all of `E`; `one_extra_insufficient` is sharper (every code has sign
  `+1` on the leading eight bits).

Weight.  The general obstruction is a MINIMAL-WIDTH phenomenon: with slack `s = h` every word
of every width has a two-code certificate in which every block character (indeed every
character through one position) cancels, with no LP.  The price is the premise `P_hole`: all
nonempty characters of `z` on `range K` avoiding position `k - 1`, a different hypothesis from
`P_k` small (it omits the characters of `range k` through `k - 1` and adds wider ones, e.g. the
full holed set `range K \ {k - 1}`).  It is OPEN for `z = √2 / M`; nothing here reaches `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExemptCancel

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase MultPhase CarrySound

/-! ## Multiplication by `M` at any target width -/

/-- `MultPhase.code_mult` at target width `m`. -/
theorem code_mult_m (z : ℝ) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {a m : ℕ} (ha : m ≤ a) {v : ℕ}
    (hv : ⌊(2 : ℝ) ^ a * orb z n⌋ = v) :
    ∃ c < M, code m ((2 : ℝ) ^ n * (M * z)) = (((M * v + c) % 2 ^ a) / 2 ^ (a - m) : ℕ) := by
  set t := orb z n
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  set Q : ℝ := (2 : ℝ) ^ a
  have hQ : 0 < Q := by positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Int.floor_eq_iff] at hv
  push_cast at hv
  set s : ℕ := ⌊Q * (M * t)⌋₊
  have hs1 : (s : ℝ) ≤ Q * (M * t) := Nat.floor_le (by positivity)
  have hs2 : Q * (M * t) < s + 1 := Nat.lt_floor_add_one _
  have hs3 : M * v ≤ s := by
    have : ((M * v : ℕ) : ℝ) ≤ Q * (M * t) := by push_cast; nlinarith [hv.1]
    exact Nat.le_floor this
  have hs4 : s < M * v + M := by
    have : Q * (M * t) < ((M * v + M : ℕ) : ℝ) := by push_cast; nlinarith [hv.2]
    exact_mod_cast (Nat.floor_lt (by positivity)).mpr this
  refine ⟨s - M * v, by omega, ?_⟩
  rw [show M * v + (s - M * v) = s by omega]
  set q := s / 2 ^ a
  set r := s % 2 ^ a
  have hsq : (s : ℝ) = Q * q + r := by
    have := Nat.div_add_mod s (2 ^ a)
    have : ((2 ^ a * q + r : ℕ) : ℝ) = (s : ℝ) := by rw [this]
    push_cast at this; simp only [Q]; linarith
  have hrQ : (r : ℝ) + 1 ≤ Q := by
    have : r + 1 ≤ 2 ^ a := Nat.mod_lt _ (by positivity)
    have : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have e1 : (2 : ℝ) ^ n * (M * z) = M * t + ((M * ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) := by
    have h := Int.floor_add_fract ((2 : ℝ) ^ n * z)
    push_cast
    have ht : t = Int.fract ((2 : ℝ) ^ n * z) := rfl
    rw [ht]
    linear_combination (-(M : ℝ)) * h
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hfr : Int.fract ((2 : ℝ) ^ n * (M * z)) = M * t - q := by
    have e1' : (2 : ℝ) ^ n * (M * z) = M * t + (((M : ℤ) * ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) := by
      rw [e1]
    rw [e1', Int.fract_add_intCast, Int.fract_eq_iff]
    refine ⟨?_, ?_, q, by push_cast; ring⟩
    · nlinarith
    · nlinarith
  unfold MenuCount.code
  rw [hfr]
  have hX1 : (r : ℝ) ≤ Q * (M * t - q) := by nlinarith
  have hX2 : Q * (M * t - q) < r + 1 := by nlinarith
  set D : ℕ := 2 ^ (a - m)
  have hQD : Q = 2 ^ m * D := by
    simp only [Q, D]; push_cast
    rw [← pow_add, show m + (a - m) = a by omega]
  have hD : (0 : ℝ) < D := by positivity
  set e := r / D
  have hre : (r : ℝ) = D * e + (r % D : ℕ) := by
    have := Nat.div_add_mod r D
    have : ((D * e + r % D : ℕ) : ℝ) = (r : ℝ) := by rw [this]
    push_cast at this; linarith
  have hf : ((r % D : ℕ) : ℝ) + 1 ≤ D := by
    have : r % D + 1 ≤ D := Nat.mod_lt _ (by positivity)
    exact_mod_cast this
  have hf0 : (0 : ℝ) ≤ ((r % D : ℕ) : ℝ) := by positivity
  rw [Int.floor_eq_iff]
  push_cast
  rw [hQD] at hX1 hX2
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · have : (D : ℝ) * e ≤ 2 ^ m * D * (M * t - q) := by linarith
    nlinarith
  · have : 2 ^ m * D * (M * t - q) < D * e + D := by linarith
    nlinarith

variable (z : ℝ)

/-- Starts `n < N` where the `m`-bit window of `M z` is `W`. -/
noncomputable def FMm (M m W N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => code m ((2 : ℝ) ^ n * (M * z)) = W).card

theorem occ_le_FMm {M a m v W : ℕ} (hM : 1 ≤ M) (ha : m ≤ a) (w : ℕ → ℕ)
    (hv : ∑ i ∈ Finset.range a, 2 ^ (a - 1 - i) * w i = v) (hs : SendsG M v a m W) (N : ℕ) :
    occW (dg z) a w N ≤ FMm z M m W N := by
  unfold occW FMm
  refine Finset.card_le_card fun n hn => ?_
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  obtain ⟨c, hc, hcode⟩ := code_mult_m z n hM ha (window_of_digits z hn.2 hv)
  rw [hcode, hs c hc]

/-- Occurrences of distinct sending codes are disjoint. -/
theorem occ_sum_le {M K m W : ℕ} (hM : 1 ≤ M) (hm : m ≤ K) (C : Finset ℕ)
    (hC : ∀ v ∈ C, v < 2 ^ K ∧ SendsG M v K m W) (N : ℕ) :
    ∑ v ∈ C, occW (dg z) K (wk K v) N ≤ FMm z M m W N := by
  unfold occW
  rw [← Finset.card_biUnion]
  · unfold FMm
    refine Finset.card_le_card fun n hn => ?_
    rw [Finset.mem_biUnion] at hn
    obtain ⟨v, hv, hn⟩ := hn
    have := occ_le_FMm z hM hm (wk K v) (valk K v (hC v hv).1) (hC v hv).2 (n + 1)
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨c, hc, hcode⟩ := code_mult_m z n hM hm (window_of_digits z hn.2
      (valk K v (hC v hv).1))
    rw [hcode, (hC v hv).2 c hc]
  · intro v hv v' hv' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    apply hne
    rw [← valk K v (hC v hv).1, ← valk K v' (hC v' hv').1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [← h1.2 i hi, ← h2.2 i hi]

/-- The non-exempt proper-or-top characters: nonempty `t ⊆ range K` outside `E`. -/
noncomputable def PE (K : ℕ) (E : Finset (Finset ℕ)) (N : ℕ) : ℤ :=
  ∑ t ∈ (Finset.range K).powerset.filter (fun t => t ≠ ∅ ∧ t ∉ E), |S (dg z) t N|

/-- **Exempt-block cancellation.** -/
theorem cancel_lower {M K m W : ℕ} (hM : 1 ≤ M) (hm : m ≤ K) (C : Finset ℕ)
    (hC : ∀ v ∈ C, v < 2 ^ K ∧ SendsG M v K m W) (lam : ℕ → ℕ) (Λ : ℕ)
    (hlam : ∀ v ∈ C, lam v ≤ Λ) (E : Finset (Finset ℕ)) (hE : ∅ ∉ E)
    (hcancel : ∀ t ∈ E, ∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i) = 0) (N : ℕ) :
    (∑ v ∈ C, (lam v : ℤ)) * (N - PE z K E N) ≤ 2 ^ K * Λ * FMm z M m W N := by
  set L : ℤ := ∑ v ∈ C, (lam v : ℤ)
  -- expansion of each weighted occurrence count
  have hexp : ∑ v ∈ C, (lam v : ℤ) * (2 ^ K * occW (dg z) K (wk K v) N) =
      ∑ t ∈ (Finset.range K).powerset,
        (∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)) * S (dg z) t N := by
    simp_rw [occ_moments (dg z) (dg_lt z) K (wk K _) (wk_lt K _) N, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  -- split off the empty set and the exempt sets
  have hsplit : ∑ t ∈ (Finset.range K).powerset,
      (∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)) * S (dg z) t N ≥ L * N - L * PE z K E N := by
    set f := fun t : Finset ℕ =>
      (∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)) * S (dg z) t N
    have h0 : (∅ : Finset ℕ) ∈ (Finset.range K).powerset := Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ h0]
    change f ∅ + ∑ x ∈ ((Finset.range K).powerset).erase ∅, f x ≥ L * N - L * PE z K E N
    have hf0 : f ∅ = L * N := by
      simp only [f, Finset.prod_empty, mul_one, S_empty, L]
    have hrest : ∀ t ∈ ((Finset.range K).powerset).erase ∅,
        -(L * |S (dg z) t N|) * (if t ∉ E then 1 else 0) ≤ f t := by
      intro t ht
      by_cases htE : t ∈ E
      · simp only [f, hcancel t htE, zero_mul, htE, not_true_eq_false, if_false, mul_zero,
          le_refl]
      · simp only [htE, not_false_eq_true, if_true, mul_one, f]
        have hb : |∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)| ≤ L := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun v _ => ?_
          rcases prod_pm t (wk K v) (wk_lt K v) with h | h <;> rw [h] <;> simp
        have := abs_mul (∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)) (S (dg z) t N)
        have h1 := neg_abs_le ((∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)) * S (dg z) t N)
        have h2 : |∑ v ∈ C, (lam v : ℤ) * ∏ i ∈ t, sg (wk K v i)| * |S (dg z) t N| ≤
            L * |S (dg z) t N| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        linarith
    have hsum := Finset.sum_le_sum hrest
    have hPE : ∑ t ∈ ((Finset.range K).powerset).erase ∅,
        -(L * |S (dg z) t N|) * (if t ∉ E then 1 else 0) = -(L * PE z K E N) := by
      unfold PE
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
      have : ((Finset.range K).powerset).erase ∅ ⊆ (Finset.range K).powerset :=
        Finset.erase_subset _ _
      rw [← Finset.sum_subset this]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ ∅ := Finset.ne_of_mem_erase ht
        by_cases htE : t ∈ E <;> simp [htE, hne]
      · intro t _ ht
        have : t = ∅ := by
          by_contra hne; exact ht (Finset.mem_erase.mpr ⟨hne, by assumption⟩)
        subst this; simp [hE]
    rw [hf0]
    linarith
  -- the upper side
  have hup : ∑ v ∈ C, (lam v : ℤ) * (2 ^ K * occW (dg z) K (wk K v) N) ≤
      2 ^ K * Λ * FMm z M m W N := by
    have h1 : ∑ v ∈ C, (lam v : ℤ) * (2 ^ K * occW (dg z) K (wk K v) N) ≤
        ∑ v ∈ C, (Λ : ℤ) * (2 ^ K * occW (dg z) K (wk K v) N) := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlam v hv) (by positivity)
    have h2 : (∑ v ∈ C, occW (dg z) K (wk K v) N : ℤ) ≤ FMm z M m W N := by
      exact_mod_cast occ_sum_le z hM hm C hC N
    have h3 : ∑ v ∈ C, (Λ : ℤ) * (2 ^ K * occW (dg z) K (wk K v) N) =
        (Λ : ℤ) * 2 ^ K * ∑ v ∈ C, (occW (dg z) K (wk K v) N : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring
    have h4 : (0 : ℤ) ≤ Λ * 2 ^ K := by positivity
    have := mul_le_mul_of_nonneg_left h2 h4
    nlinarith
  rw [mul_sub]
  linarith

/-! ## Every word, bounded slack: the two-code witness -/

/-- Index sets through position `p`. -/
def through (K p : ℕ) : Finset (Finset ℕ) := (Finset.range K).powerset.filter (fun t => p ∈ t)

theorem empty_not_through (K p : ℕ) : ∅ ∉ through K p := by simp [through]

/-- Interpretation: at `K = k + s` with `s < k`, every block window `[j, j + k)`, `j ≤ s`, lies
in `range K` and passes through position `k - 1`; so `through K (k - 1)` contains every
block character. -/
theorem block_through {k s j : ℕ} (hs : s < k) (hj : j ≤ s) :
    Finset.Ico j (j + k) ∈ through (k + s) (k - 1) := by
  simp only [through, Finset.mem_filter, Finset.mem_powerset, Finset.mem_Ico]
  refine ⟨fun i hi => ?_, by omega, by omega⟩
  rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega

/-- Two codes that differ only at position `p` have opposite signs on every character through
`p`. -/
theorem hole_cancel {K p v v' : ℕ} (hp : p < K)
    (hflip : ∀ i < K, wk K v' i = if i = p then 1 - wk K v i else wk K v i) {t : Finset ℕ}
    (ht : t ∈ through K p) :
    ∏ i ∈ t, sg (wk K v' i) = -∏ i ∈ t, sg (wk K v i) := by
  simp only [through, Finset.mem_filter, Finset.mem_powerset] at ht
  obtain ⟨hsub, hi0⟩ := ht
  rw [← Finset.mul_prod_erase t _ hi0, ← Finset.mul_prod_erase t _ hi0]
  have hrest : ∏ i ∈ t.erase p, sg (wk K v' i) = ∏ i ∈ t.erase p, sg (wk K v i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    have hik : i < K := Finset.mem_range.mp (hsub (Finset.mem_of_mem_erase hi))
    rw [hflip i hik, if_neg hne]
  rw [hrest, hflip p hp, if_pos rfl]
  have hb := wk_lt K v p
  interval_cases (wk K v p) <;> simp [sg]

/-- **Bounded-slack frequency bound at every word** (any real `z`), from
`ProtectedSlackPair.protected_pair`: with every character through position `k - 1` exempt
(`k = m + h`), hence every block character (`block_through`),
`2 (N - P_hole) ≤ 2^K F_W(M z)`, where `P_hole` sums `|S_t|` over nonempty `t ⊆ range K`
AVOIDING position `k - 1`. -/
theorem hole_freq (z : ℝ) {M h m s W : ℕ} (ho : Odd M) (hh : 0 < h) (hm : 0 < m)
    (hfit : M * 2 ^ s + M ≤ 2 ^ (h + s)) (hs : s < m + h) (hW : W < 2 ^ m) (N : ℕ) :
    2 * ((N : ℤ) - PE z (m + (h + s)) (through (m + (h + s)) (m + h - 1)) N) ≤
      2 ^ (m + (h + s)) * 1 * FMm z M m W N := by
  obtain ⟨v, hv, hv1, hs0, hs1, hflip, -⟩ :=
    ProtectedSlackPair.protected_pair ho hh hm hfit hs hW
  have hM1 : 1 ≤ M := by obtain ⟨j, hj⟩ := ho; omega
  have hne : v ≠ v + 2 ^ s := by have := Nat.one_le_two_pow (n := s); omega
  have := cancel_lower z (M := M) (K := m + (h + s)) (m := m) (W := W) hM1 (by omega)
    {v, v + 2 ^ s} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hv, hs0⟩
      · exact ⟨hv1, hs1⟩)
    (fun _ => 1) 1 (fun _ _ => le_refl _) _ (empty_not_through _ _)
    (by
      intro t ht
      rw [Finset.sum_pair hne, hole_cancel (by omega) hflip ht]
      ring) N
  simpa [Finset.sum_pair hne] using this

/-- The uniform choice `s = h` (`ProtectedSlackPair.uniform_fit`): at code width `m + 2h` every
word of every width `m ≥ 1` has the bound, for every odd `M < 2^h`. -/
theorem hole_freq_h (z : ℝ) {M h m W : ℕ} (ho : Odd M) (hMB : M < 2 ^ h) (hm : 0 < m)
    (hW : W < 2 ^ m) (N : ℕ) :
    2 * ((N : ℤ) - PE z (m + (h + h)) (through (m + (h + h)) (m + h - 1)) N) ≤
      2 ^ (m + (h + h)) * 1 * FMm z M m W N := by
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; obtain ⟨j, hj⟩ := ho; simp at hMB; omega
    · exact h0
  exact hole_freq z ho hh hm (ProtectedSlackPair.uniform_fit hMB) (by omega) hW N

/-! ## What the premise excludes -/

/-- For `k ≥ 2` and `s ≥ 1` the lag-`k` pair `{0, k}` is one of the characters `P_hole` sums:
it lies in `range (k + s)`, is nonempty, and avoids position `k - 1`. -/
theorem lag_pair_mem {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    ({0, k} : Finset ℕ) ∈ (Finset.range (k + s)).powerset.filter
      (fun t => t ≠ ∅ ∧ t ∉ through (k + s) (k - 1)) := by
  simp only [Finset.mem_filter, Finset.mem_powerset, through, not_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, by simp, fun _ => by omega⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [Finset.mem_range]; omega

/-- On a `k`-periodic digit stream the lag-`k` pair moment is exactly `N`. -/
theorem periodic_lag (d : ℕ → ℕ) (hd : ∀ n, d n < 2) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, d (n + k) = d n) (N : ℕ) : S d {0, k} N = N := by
  unfold S
  have : ∀ n ∈ Finset.range N, ∏ i ∈ ({0, k} : Finset ℕ), sg (d (n + i)) = 1 := by
    intro n _
    rw [Finset.prod_pair (by omega), Nat.add_zero, hper n]
    exact sg_sq (hd n)
  rw [Finset.sum_congr rfl this]
  simp

/-- **The premise excludes every `k`-periodic model** (in particular the odd-parity periodic
ensemble of `MultObstruction`): if the digits of `z` are `k`-periodic, `P_hole ≥ N` at every
slack `s ≥ 1`. -/
theorem periodic_hole_large (z : ℝ) {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hper : ∀ n, dg z (n + k) = dg z n) (N : ℕ) :
    (N : ℤ) ≤ PE z (k + s) (through (k + s) (k - 1)) N := by
  unfold PE
  have hmem := lag_pair_mem hk hs
  have h1 := Finset.single_le_sum (f := fun t => |S (dg z) t N|)
    (fun t _ => abs_nonneg _) hmem
  rw [periodic_lag (dg z) (dg_lt z) (by omega) hper N] at h1
  simpa using h1

/-! ## The certificate at `M = 7`, `ℓ = 6` -/

/-- The exempt block family at `k = 12`, `K = 13`. -/
def E13 : Finset (Finset ℕ) := {Finset.range 12, Finset.Ico 1 13, Finset.range 13}

/-- **Kernel certificate**: `6762` and `7932` send `W = 398` (target width `9`, code width
`13`) under `× 7` for every carry, with opposite signs on all three exempt block characters. -/
theorem seven_cert : SendsG 7 6762 13 9 398 ∧ SendsG 7 7932 13 9 398 ∧
    ∀ t ∈ E13, ∏ i ∈ t, sg (wk 13 6762 i) = -∏ i ∈ t, sg (wk 13 7932 i) := by
  unfold SendsG E13; decide +kernel

/-- **`M = 7`, the obstruction word `398`, beaten at one bit of slack**: for every real `z`,
`2 N - 2 P_E(z) ≤ 2^13 F_398(7 z)` with all three block characters exempt. -/
theorem seven_freq (N : ℕ) :
    2 * ((N : ℤ) - PE z 13 E13 N) ≤ 2 ^ 13 * 1 * FMm z 7 9 398 N := by
  obtain ⟨h1, h2, h3⟩ := seven_cert
  have := cancel_lower z (M := 7) (K := 13) (m := 9) (W := 398) (by norm_num) (by norm_num)
    {6762, 7932} (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨by norm_num, h1⟩
      · exact ⟨by norm_num, h2⟩)
    (fun _ => 1) 1 (fun _ _ => le_refl _) E13 (by unfold E13; decide)
    (by
      intro t ht
      rw [Finset.sum_pair (by norm_num), h3 t ht]
      ring) N
  simpa using this

/-- Teeth, kernel: at `M = 3`, `W = 38`, `K = 9`, no two direct codes have opposite signs on
all of `[0,8)`, `[1,9)`, `[0,9)`. -/
theorem three_slack_one_fails : ∀ v ∈ Finset.range 512, ∀ v' ∈ Finset.range 512,
    SendsG 3 v 9 6 38 → SendsG 3 v' 9 6 38 →
    ¬ ((∏ i ∈ Finset.range 8, sg (wk 9 v i)) = -∏ i ∈ Finset.range 8, sg (wk 9 v' i) ∧
      (∏ i ∈ Finset.Ico 1 9, sg (wk 9 v i)) = -∏ i ∈ Finset.Ico 1 9, sg (wk 9 v' i) ∧
      (∏ i ∈ Finset.range 9, sg (wk 9 v i)) = -∏ i ∈ Finset.range 9, sg (wk 9 v' i)) := by
  unfold SendsG; decide +kernel

end NormalNumbers.SqrtTwoRoutes.ExemptCancel
