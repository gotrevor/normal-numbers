/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExemptCancel

/-!
# One lag statistic defeats the general obstruction at every word

Following the lag-threshold LP, `SevenPhase.minority` (k = 7, words
`14`, `17`) generalised to every odd multiplier, every target width, every word, at the
MINIMAL code width `k = m + h` and with ONE direct code.

* `minimal_code`: for odd `M ≤ 2^h` and `W < 2^m` the `× M` preimage of `2^h W` modulo `2^k` is an
  all-carry direct code for `W` (offset `0`).
* **`lag_word`** (every real `z`): `lagc_k(z, N) - 2 - P_k(z, N) ≤ 2^k F_W(M z, N)`.  Proof: the
  code's parity class `s` holds `(N + s T_k)/2` windows, at least `lagc_k / 2 - 1` of them
  (`MultPhase.lag_le_k`: a lag-`k` mismatch at `n` makes windows `n`, `n + 1` of opposite
  parity), and `MultPhase.walsh_lower_k` spreads them over the class up to `P_k`.
* `lag_word_freq`: if `P_k ≤ N / 4` and `lagc_k ≥ N / 2` along a sequence, then
  `N ≤ 2^(k+2) F_W + 8` there (all words at once).
* **`changes_word`**: `changes_N((2^k - 1) z) - 4 - 2 P_k ≤ 2^(k+1) F_W`: an absent word forces
  `(2^k - 1) z` to have at most `2 P_k + 4` binary digit changes (`SqrtThirdLag.changes_le_lag`).

Sharpness (numerics `experiments/mult_obstruction/lag_threshold.py`, LP over shift-invariant
measures on `(k+1)`-blocks with zero proper width-`k` moments and zero mass on every direct
code for `W`): for the `MultObstruction` words (`M = 3, ℓ = 4`) and the `SevenPhase`
exceptions `14`, `17`, every feasible measure has lag-`k` correlation EXACTLY `1`; the
neighbouring word `37` is infeasible.  Reason: zero proper moments make the `k`-block law
`(1 + τ χ_top) / 2^k`; a dead code of one parity forces `τ = ∓1`; equal parity of consecutive
windows is `z_n = z_(n+k)`.  The odd periodic ensemble (`MultObstruction.odd_moment_zero`,
`obstruction`) realises correlation `1`.  So the lag threshold `1` cannot be lowered.

Recurrence: `recur_of_gap` (unbounded `lagc_k - P_k` along any sequence makes
`W` recur), `gap_of_sqrt` (a `√N` lag floor plus the OPEN square-root premise
`ProperSqrtSmall`), and **`sqrt_two_recur_odd` / `sqrt_two_recur_even`**: every binary word of
`√2` recurs under `ProperSqrtSmall (√2 / 3) k` at one width (`k = m + 2` for odd `m`,
`m + 3` for even `m`), with the UNCONDITIONAL lag floor `SqrtThirdWords.lag_odd`; no linear
lag premise.  HONEST COMPARISON: `smallPen_of_proper` shows `ProperSqrtSmall` implies the
existing `SqrtThirdWords.SmallPen` (one signed sum, one-sided), so at `M = 3` these corollaries
are DOMINATED by `SqrtThirdWords.sqrt_two_odd` (`gap_of_sqrt` is `unbounded_of_lag` with `P_k`
for `Pen`).  New here: `lag_word` / `recur_of_gap` for every odd `M` and every width.
`ProperSqrtSmall` follows from `liminf P_k / √N = 0`; a heuristic argument suggests
that holds almost surely for fair random digits (motivation only).

Which lags separate: `periodic_lag_mod` (on a `k`-periodic stream lag `l` acts as lag
`l mod k`) and `odd_lag_zero` (the odd ensemble has zero lag-`r` correlation, `0 < r < k`): only
lags at multiples of `k` can play the role of the lag-`k` count.

Weight.  The premise is `P_k = o(N)` PLUS a LINEAR-scale lag count, `lagc_k ≥ c N` with
`c > 0` beating the proper mass; for `√2 / M` this is OPEN (the arithmetic of `SqrtThirdLag`
gives `lagc ≥ c √N` only).  It is much weaker than `ExemptCancel.hole_freq`'s `P_hole = o(N)`
(which needs the lag-`k` correlation to vanish, not just stay below `1`).  It says nothing about
`√2` unconditionally.
-/

namespace NormalNumbers.SqrtTwoRoutes.LagWord

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase MultPhase CarrySound ExemptCancel

/-- An all-carry direct code at the minimal width, for every word. -/
theorem minimal_code {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hW : W < 2 ^ m) :
    ∃ v < 2 ^ (m + h), SendsG M v (m + h) m W := by
  have hcop : Nat.Coprime M (2 ^ (m + h)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_left.mpr hM).symm
  obtain ⟨v, hv, hvm⟩ := Nat.exists_mul_mod_eq_of_coprime (2 ^ h * W) hcop (by positivity)
  have hlt : 2 ^ h * W < 2 ^ (m + h) := by
    rw [pow_add, Nat.mul_comm (2 ^ m)]
    exact Nat.mul_lt_mul_of_pos_left hW (by positivity)
  rw [Nat.mod_eq_of_lt hlt] at hvm
  exact ⟨v, hv, direct_sound (t := 0) hW (by rw [hvm]; ring) (by omega)⟩

/-- **Lag defeats the obstruction at every word.** -/
theorem lag_word (z : ℝ) {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hW : W < 2 ^ m) (N : ℕ) :
    (lagc (dg z) (m + h) N : ℤ) - 2 - Pk z (m + h) N ≤ 2 ^ (m + h) * FMm z M m W N := by
  obtain ⟨v, hv, hs⟩ := minimal_code hM hMB hW
  have hM1 : 1 ≤ M := by obtain ⟨j, hj⟩ := hM; omega
  have i1 := walsh_lower_k z (k := m + h) (by omega) v N
  have l1 := lag_le_k z (m + h) (sgnk (m + h) v) (sgnk_pm _ _) N
  have o := occ_le_FMm z hM1 (by omega) (wk (m + h) v) (valk _ v hv) hs N
  have o' : (2 : ℤ) ^ (m + h) * occW (dg z) (m + h) (wk (m + h) v) N ≤
      2 ^ (m + h) * FMm z M m W N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast o) (by positivity)
  linarith

/-- Along any sequence with `4 P_k ≤ N ≤ 2 lagc_k`, every word has linear count. -/
theorem lag_word_freq (z : ℝ) {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hW : W < 2 ^ m) {N : ℕ} (hP : 4 * Pk z (m + h) N ≤ N)
    (hL : (N : ℤ) ≤ 2 * lagc (dg z) (m + h) N) :
    (N : ℤ) ≤ 2 ^ (m + h + 2) * FMm z M m W N + 8 := by
  have := lag_word z hM hMB hm hW N
  rw [pow_add]
  norm_num
  linarith

/-- **Words of `M z` are forced by digit changes of `(2^k - 1) z`** (with
`SqrtThirdLag.changes_le_lag`): `changes_N((2^k - 1) z) - 4 - 2 P_k(z, N+1) ≤ 2^(k+1) F_W(N+1)`.
So if `W` is absent from `M z` on `[0, N]`, then `(2^k - 1) z` has at most `2 P_k + 4` binary
digit changes before `N`: the obstruction words reduce exactly to the digit-change density of
`(2^k - 1) z`, which `ChangePoly` bounds below only at `√N` scale for quadratic irrationals. -/
theorem changes_word (z : ℝ) {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hW : W < 2 ^ m) (N : ℕ) :
    (ChangeTransfer.changeCount (((2 : ℝ) ^ (m + h) - 1) * z) N : ℤ) - 4 -
        2 * Pk z (m + h) (N + 1) ≤ 2 ^ (m + h + 1) * FMm z M m W (N + 1) := by
  have h1 := lag_word z hM hMB hm hW (N + 1)
  have h2 := SqrtThirdLag.changes_le_lag z (m + h) N
  have h2' : (ChangeTransfer.changeCount (((2 : ℝ) ^ (m + h) - 1) * z) N : ℤ) ≤
      2 * lagc (dg z) (m + h) (N + 1) := by exact_mod_cast h2
  rw [pow_succ]
  linarith

/-! ## Which lags separate -/

theorem periodic_shift (d : ℕ → ℕ) {k : ℕ} (hper : ∀ n, d (n + k) = d n) (n l : ℕ) :
    d (n + l) = d (n + l % k) := by
  conv_lhs => rw [← Nat.mod_add_div l k]
  induction l / k with
  | zero => simp
  | succ q ih => rw [show n + (l % k + k * (q + 1)) = n + (l % k + k * q) + k by ring, hper, ih]

/-- On a `k`-periodic stream the lag-`l` moment equals the lag-`(l mod k)` moment. -/
theorem periodic_lag_mod (d : ℕ → ℕ) {k l : ℕ} (hper : ∀ n, d (n + k) = d n)
    (hl : l % k ≠ 0) (hl0 : l ≠ 0) (N : ℕ) : S d {0, l} N = S d {0, l % k} N := by
  unfold S
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_pair (Ne.symm hl0), Finset.prod_pair (Ne.symm hl), periodic_shift d hper n l]

/-- The odd ensemble has zero lag-`r` correlation for `0 < r < k` (`k ≥ 3`): with
`periodic_lag_mod`, a lag premise at a shift `l` with `k ∤ l` is met by the obstruction
ensemble, so only lags at multiples of `k` can replace `lag_word`'s lag-`k` count. -/
theorem odd_lag_zero {k r : ℕ} (hk : 3 ≤ k) (hr0 : 0 < r) (hrk : r < k) :
    ∑ v ∈ (Finset.range (2 ^ k)).filter (fun v => sgnk k v = -1),
      ∏ i ∈ ({0, r} : Finset ℕ), sg (wk k v i) = 0 := by
  apply MultObstruction.odd_moment_zero
  unfold proper
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, by simp, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  · intro h
    have h1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have h2 : 2 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [← h] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega

/-! ## Recurrence in `√2` from a square-root-scale proper premise -/

/-- Unbounded `lagc_k - P_k` along any sequence makes `W` recur in `M z`. -/
theorem recur_of_gap (z : ℝ) {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hW : W < 2 ^ m)
    (hgap : ∀ B : ℤ, ∃ N, B ≤ (lagc (dg z) (m + h) N : ℤ) - Pk z (m + h) N) :
    ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * (M * z)) = W := by
  intro L
  by_contra hc
  push Not at hc
  have hF : ∀ N, FMm z M m W N ≤ L := by
    intro N
    unfold FMm
    calc _ ≤ (Finset.range L).card := Finset.card_le_card fun n hn => by
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
            by_contra hnl; push Not at hnl; exact hc n hnl hn.2
      _ = L := Finset.card_range L
  obtain ⟨N, hN⟩ := hgap (2 ^ (m + h) * L + 3)
  have h1 := lag_word z hM hMB hm hW N
  have h2 : (FMm z M m W N : ℤ) ≤ L := by exact_mod_cast hF N
  have h3 : (2 : ℤ) ^ (m + h) * FMm z M m W N ≤ 2 ^ (m + h) * L :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **OPEN premise, square-root scale**: for every `C` some `N` has `(C (P_k + C))² ≤ N`.
It follows from `liminf P_k(N) / √N = 0` (take `P_k ≤ √N / (2C)` and `N ≥ 4 C^4`), which a
heuristic argument suggests holds almost surely for fair random digits at fixed `k`
(finite-dependence CLT on superfast blocks plus Borel-Cantelli; motivation only, not formalised). -/
def ProperSqrtSmall (x : ℝ) (k : ℕ) : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ((C : ℤ) * (Pk x k N + C)) ^ 2 ≤ N

/-- A `√N` lag floor plus `ProperSqrtSmall` gives an unbounded gap `lagc_k - P_k`. -/
theorem gap_of_sqrt (x : ℝ) {k K : ℕ} (hK : ∀ N, N ≤ K * (lagc (dg x) k N + 1) ^ 2)
    (h : ProperSqrtSmall x k) : ∀ B : ℤ, ∃ N, B ≤ (lagc (dg x) k N : ℤ) - Pk x k N := by
  intro B
  obtain ⟨N, hN⟩ := h (K + 1 + B.toNat)
  refine ⟨N, ?_⟩
  set C : ℤ := ((K + 1 + B.toNat : ℕ) : ℤ) with hC
  set P := Pk x k N
  set Y : ℤ := (lagc (dg x) k N : ℤ) + 1
  have hY0 : Y = ((lagc (dg x) k N + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hP : 0 ≤ P := Pk_nonneg x k N
  have hKC : (K : ℤ) + 1 ≤ C := by rw [hC]; push_cast; omega
  have hBC : B ≤ C := by rw [hC]; push_cast; have := Int.self_le_toNat B; omega
  have hY : 0 ≤ Y := by positivity
  have hlag : (N : ℤ) ≤ K * Y ^ 2 := by
    have := hK N
    rw [hY0]; exact_mod_cast this
  have hC1 : 1 ≤ C := by omega
  -- `C² (P + C)² ≤ K Y² ≤ C Y²`, so `(P + C)² ≤ C (P + C)² ≤ Y²`
  have e1 : (C * (P + C)) ^ 2 ≤ C * Y ^ 2 := by
    have : (K : ℤ) * Y ^ 2 ≤ C * Y ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    linarith
  have e2 : (P + C) ^ 2 ≤ Y ^ 2 := by
    have hX : 0 ≤ (P + C) ^ 2 := sq_nonneg _
    have : C * (C * (P + C) ^ 2) ≤ C * Y ^ 2 := by nlinarith
    have h3 : C * (P + C) ^ 2 ≤ Y ^ 2 := le_of_mul_le_mul_left this (by omega)
    nlinarith
  have e3 : P + C ≤ Y := by nlinarith
  omega

/-- **Every word of odd length `m` recurs in `√2`** under `ProperSqrtSmall (√2 / 3) (m + 2)`.
The lag floor is UNCONDITIONAL (`SqrtThirdWords.lag_odd`, `k = m + 2` odd); no linear-lag
premise.  `M = 3`, `h = 2`, minimal width `m + 2`. -/
theorem sqrt_two_recur_odd {m W : ℕ} (hm : Odd m) (hW : W < 2 ^ m)
    (h : ProperSqrtSmall SqrtThirdLag.z (m + 2)) :
    ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  obtain ⟨K, hK⟩ := SqrtThirdWords.lag_odd (k := m + 2) (by
    obtain ⟨j, hj⟩ := hm; exact ⟨j + 1, by omega⟩)
  have hrec := recur_of_gap SqrtThirdLag.z (M := 3) (h := 2) (by decide) (by norm_num)
    (by obtain ⟨j, hj⟩ := hm; omega) hW (gap_of_sqrt _ hK h)
  have e : ((3 : ℕ) : ℝ) * SqrtThirdLag.z = Real.sqrt 2 := by
    unfold SqrtThirdLag.z; push_cast; ring
  intro L
  obtain ⟨n, hn, hc⟩ := hrec L
  exact ⟨n, hn, by rw [← e]; exact hc⟩

/-- Dropping the last bit of a window: `code (m+1) y = 2 W` gives `code m y = W`. -/
theorem code_prefix {y : ℝ} {m : ℕ} {W : ℤ} (h : code (m + 1) y = 2 * W) : code m y = W := by
  unfold MenuCount.code at h ⊢
  rw [Int.floor_eq_iff] at h ⊢
  have hp : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [hp] at h
  push_cast at h
  constructor <;> nlinarith [h.1, h.2]

/-- **Every word of even length recurs in `√2`** under `ProperSqrtSmall (√2 / 3) (m + 3)`, via
its odd-length extension `W 0`. -/
theorem sqrt_two_recur_even {m W : ℕ} (hm : Even m) (hW : W < 2 ^ m)
    (h : ProperSqrtSmall SqrtThirdLag.z (m + 1 + 2)) :
    ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  have hodd : Odd (m + 1) := by obtain ⟨j, hj⟩ := hm; exact ⟨j, by omega⟩
  have h2W : 2 * W < 2 ^ (m + 1) := by rw [pow_succ]; omega
  intro L
  obtain ⟨n, hn, hc⟩ := sqrt_two_recur_odd hodd h2W h L
  exact ⟨n, hn, code_prefix (by rw [hc]; push_cast; ring)⟩

/-- **Dominance (honest comparison)**: `ProperSqrtSmall` implies `SqrtThirdWords.SmallPen` for
every binary word, since `Pen_w ≤ P_k`.  So `sqrt_two_recur_odd` also follows from the existing
`SqrtThirdWords.sqrt_two_odd` (same minimal code `4u`, `3 u ≡ W`), whose one-sided single-sum
premise is weaker; the new content here is `lag_word` / `recur_of_gap` for EVERY odd `M`. -/
theorem smallPen_of_proper {x : ℝ} {k : ℕ} (h : ProperSqrtSmall x k) (w : ℕ → ℕ)
    (hw : ∀ i, w i < 2) : SqrtThirdWords.SmallPen x k w := by
  intro C
  obtain ⟨N, hN⟩ := h C
  refine ⟨N, le_trans ?_ hN⟩
  have hPen : SqrtThirdLag.Pen (dg x) k w N ≤ Pk x k N := by
    unfold SqrtThirdLag.Pen Pk
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases prod_pm t w hw with h | h <;> rw [h] <;>
      simp only [one_mul, neg_mul, neg_neg] <;> [exact neg_le_abs _; exact le_abs_self _]
  have hP := Pk_nonneg x k N
  have hm : max (SqrtThirdLag.Pen (dg x) k w N) 0 ≤ Pk x k N := max_le hPen hP
  have h0 : (0 : ℤ) ≤ C * (max (SqrtThirdLag.Pen (dg x) k w N) 0 + C) := by positivity
  have h1 : (C : ℤ) * (max (SqrtThirdLag.Pen (dg x) k w N) 0 + C) ≤ C * (Pk x k N + C) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact pow_le_pow_left₀ h0 h1 2

end NormalNumbers.SqrtTwoRoutes.LagWord
