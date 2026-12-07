/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LagWord

/-!
# Every denominator: the square-root lag floor for `√2 / M` and one-sum routes to every word

`SqrtThirdWords` (`M = 3`, odd widths)
generalised to every odd denominator `M` and every width `k` with `M ∤ 2^k - 1`.

* **`changes_mult`** (unconditional): with `H = 2^k - 1`, `a = ⌊H √2 / M⌋`, `y = H √2 / M - a`
  satisfies `y² + 2 a y = (2 H² - M² a²) / M²`; `M² ∤ (2H² - M²a²) 2^n` because `M` is odd and
  `M ∤ H` (`M² ∣ H²` forces `M ∣ H`).  `ChangePoly.changes_of_poly` gives `√N` changes of
  `H √2 / M`, and `lag_mult` the `√N` lag-`k` floor `N ≤ K (lagc_k + 1)²` for `√2 / M`.
* **`sqrt_two_mult`**: for odd `M ≤ 2^h`, `m ≥ 1`, `M ∤ 2^(m+h) - 1`, every word `W < 2^m` has a
  minimal all-carry code `v` (`LagWord.minimal_code`) such that the ONE signed-sum premise
  `SmallPen (√2 / M) (m + h) v` makes `W` recur in `√2 = M · (√2 / M)`.
* **`sqrt_two_every`**: `M` cannot divide both `2^k - 1` and `2^(k+1) - 1`
  (`not_both`), so for every odd `M > 1` and EVERY output width one of `m + h`, `m + h + 1` is
  admissible, with the same output word.
* `sqrt_two_disj`: `W` recurs as soon as ONE admissible denominator satisfies its premise.
* `seven_all`: `M = 7`, width `8` (`7 ∤ 255`): every five-bit word, a premise on `√2 / 7`.

Weight.  The arithmetic leg is unconditional for every admissible `(M, k)`; each word still
needs an OPEN one-sided `o(√N)` signed-sum premise, now available on any of infinitely many
numbers `√2 / M` (a disjunction, not a proof).  At `M = 3` this is `SqrtThirdWords.sqrt_two_odd`.
New: the floor at every `M` and every output width (`sqrt_two_every`), and the denominator
disjunction.  COMPARISON at `M = 7` with `MultPhase.ProperSmall8` (`2100 P_8 ≤ N` along a
sequence, all proper sums at LINEAR scale, conclusion: linear frequency of every five-bit word):
`SmallPen` asks ONE signed sum `Pen_v` to be one-sided `o(√N)` along a sequence, conclusion:
recurrence only.  These are different strengths and neither implies the other (`Pen_v ≤ P_8`
gives only `Pen_v ≤ N / 2100` from `ProperSmall8`).  It is the one-sided penalty that matters
here.  Numerics `experiments/mult_obstruction/pen_seven.py` (exact digits to `2^18`): `Pen_v ≤ 0`
at some checkpoint for 30 of 32 words on `√2 / 7`, comparable to a fair-random control;
known-answer check 0 violations (teeth: the shifted code `v + 1` gives 2139).  Nothing
unconditional about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SqrtTwoMult

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open ChangeTransfer ChangePoly SqrtThirdLag SqrtThirdWords SevenPhase MultPhase CarrySound
open ExemptCancel LagWord

/-- `√2 / M`. -/
noncomputable def zM (M : ℕ) : ℝ := Real.sqrt 2 / M

/-- **`√N` changes of `(2^k - 1) √2 / M`** for odd `M ∤ 2^k - 1`. -/
theorem changes_mult {M k : ℕ} (hM : Odd M) (hMk : ¬ M ∣ 2 ^ k - 1) :
    ∃ K : ℕ, ∀ N, N ≤ K * (changeCount (((2 : ℝ) ^ k - 1) * zM M) N + 1) ^ 2 := by
  have hM0 : 0 < M := by obtain ⟨j, hj⟩ := hM; omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  set H : ℕ := 2 ^ k - 1
  have hH1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hH : ((2 : ℝ) ^ k - 1) = (H : ℝ) := by
    simp only [H]; rw [Nat.cast_sub hH1]; push_cast; ring
  have hz0 : 0 ≤ (H : ℝ) * zM M := by unfold zM; positivity
  set a : ℕ := ⌊(H : ℝ) * zM M⌋₊
  set y : ℝ := (H : ℝ) * zM M - a
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hz0)
  have hy1 : y < 1 := by
    have := Nat.lt_floor_add_one ((H : ℝ) * zM M); simp only [y]; linarith
  have hsq : ((H : ℝ) * zM M) ^ 2 = 2 * (H : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
    unfold zM; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have ha : M ^ 2 * a ^ 2 ≤ 2 * H ^ 2 := by
    have h1 : (a : ℝ) ≤ (H : ℝ) * zM M := Nat.floor_le hz0
    have h2 : (a : ℝ) ^ 2 ≤ ((H : ℝ) * zM M) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hsq, le_div_iff₀ (by positivity)] at h2
    have : ((M ^ 2 * a ^ 2 : ℕ) : ℝ) ≤ ((2 * H ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set A : ℕ := 2 * H ^ 2 - M ^ 2 * a ^ 2
  have hA : (A : ℝ) = 2 * (H : ℝ) ^ 2 - (M : ℝ) ^ 2 * (a : ℝ) ^ 2 := by
    simp only [A]; rw [Nat.cast_sub ha]; push_cast; ring
  have hcop2 : Nat.Coprime (M ^ 2) 2 :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hM).symm
  have hnd : ∀ n, ¬ M ^ 2 ∣ A * 2 ^ n := by
    intro n hd
    have hA2 : M ^ 2 ∣ A := (Nat.Coprime.pow_right n hcop2).dvd_of_dvd_mul_right hd
    have h2H : M ^ 2 ∣ 2 * H ^ 2 := by
      have e : 2 * H ^ 2 = A + M ^ 2 * a ^ 2 := by simp only [A]; omega
      rw [e]; exact dvd_add hA2 (dvd_mul_right _ _)
    have hH2 : M ^ 2 ∣ H ^ 2 := hcop2.dvd_of_dvd_mul_left h2H
    exact hMk ((Nat.pow_dvd_pow_iff (by norm_num)).mp hH2)
  have hb : 0 < M ^ 2 := by positivity
  obtain ⟨K, hK⟩ := changes_of_poly hy0 hy1 (D := 2) (by norm_num)
    (fun i => if i = 1 then 2 * (a : ℤ) else if i = 2 then 1 else 0) (a := A) (b := M ^ 2)
    (L := M ^ 2) hb Nat.lt_two_pow_self (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      rw [hA]
      have e : y + a = (H : ℝ) * zM M := by simp only [y]; ring
      have : (y + a) ^ 2 = 2 * (H : ℝ) ^ 2 / (M : ℝ) ^ 2 := by rw [e, hsq]
      have h' : (y + a) ^ 2 * (M : ℝ) ^ 2 = 2 * (H : ℝ) ^ 2 := by
        rw [this]; field_simp
      field_simp
      linear_combination h') hnd
  refine ⟨K, fun N => ?_⟩
  have e : ((2 : ℝ) ^ k - 1) * zM M = y + ((a : ℤ) : ℝ) := by
    rw [hH]; simp only [y]; push_cast; ring
  have hc : changeCount (((2 : ℝ) ^ k - 1) * zM M) N = changeCount y N := by
    unfold changeCount; simp only [e, SixLimitPhase.dg_add_int]
  rw [hc]; exact hK N

/-- **Unconditional `√N` lag-`k` floor for `√2 / M`.** -/
theorem lag_mult {M k : ℕ} (hM : Odd M) (hMk : ¬ M ∣ 2 ^ k - 1) :
    ∃ K : ℕ, ∀ N, N ≤ K * (lagc (dg (zM M)) k N + 1) ^ 2 :=
  lag_of_changes (changes_mult hM hMk).choose_spec

/-- **One signed-sum premise per word, at any admissible denominator.** -/
theorem sqrt_two_mult {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hMk : ¬ M ∣ 2 ^ (m + h) - 1) (hW : W < 2 ^ m) :
    ∃ v < 2 ^ (m + h), SendsG M v (m + h) m W ∧
      (SmallPen (zM M) (m + h) (wk (m + h) v) →
        ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * Real.sqrt 2) = W) := by
  obtain ⟨v, hv, hs⟩ := minimal_code hM hMB hW
  refine ⟨v, hv, hs, fun hpen L => ?_⟩
  have hM1 : 1 ≤ M := by obtain ⟨j, hj⟩ := hM; omega
  obtain ⟨K, hK⟩ := lag_mult hM hMk
  obtain ⟨n, hn, hd⟩ := recurs_of_unbounded (dg (zM M)) (dg_lt (zM M)) (by omega)
    (wk (m + h) v) (wk_lt (m + h) v) (unbounded_of_lag hK hpen) L
  refine ⟨n, hn, ?_⟩
  obtain ⟨c, hc, hcode⟩ := code_mult_m (zM M) n hM1 (show m ≤ m + h by omega)
    (window_of_digits (zM M) hd (valk _ v hv))
  have e : (M : ℝ) * zM M = Real.sqrt 2 := by
    unfold zM; field_simp
  rw [e, hs c hc] at hcode
  exact hcode

/-- **Denominator disjunction**: `W` recurs in `√2` if ONE admissible `M` meets its premise. -/
theorem sqrt_two_disj {m W : ℕ} (hm : 1 ≤ m) (hW : W < 2 ^ m)
    (h : ∃ M h, Odd M ∧ M ≤ 2 ^ h ∧ ¬ M ∣ 2 ^ (m + h) - 1 ∧
      ∀ v < 2 ^ (m + h), SendsG M v (m + h) m W → SmallPen (zM M) (m + h) (wk (m + h) v)) :
    ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  obtain ⟨M, h, hM, hMB, hMk, hp⟩ := h
  obtain ⟨v, hv, hs, hrec⟩ := sqrt_two_mult hM hMB hm hMk hW
  exact hrec (hp v hv hs)

/-- `M > 1` cannot divide both `2^k - 1` and `2^(k+1) - 1`. -/
theorem not_both {M k : ℕ} (hM : 1 < M) : ¬ (M ∣ 2 ^ k - 1 ∧ M ∣ 2 ^ (k + 1) - 1) := by
  rintro ⟨h1, h2⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
  rw [e] at h2
  have : M ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 2)).mp h2
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- **Every word of every length, every odd `M > 1`**: at code width `m + h` or `m + h + 1`
there is a minimal code whose one signed-sum premise on `√2 / M` makes the word recur in `√2`. -/
theorem sqrt_two_every {M h m W : ℕ} (hM : Odd M) (hM1 : 1 < M) (hMB : M ≤ 2 ^ h) (hm : 1 ≤ m)
    (hW : W < 2 ^ m) :
    ∃ k, (k = m + h ∨ k = m + h + 1) ∧ ∃ v < 2 ^ k, SendsG M v k m W ∧
      (SmallPen (zM M) k (wk k v) → ∀ L : ℕ, ∃ n ≥ L, code m ((2 : ℝ) ^ n * Real.sqrt 2) = W) := by
  by_cases hk : M ∣ 2 ^ (m + h) - 1
  · have hk' : ¬ M ∣ 2 ^ (m + (h + 1)) - 1 := fun h' =>
      not_both (k := m + h) hM1 ⟨hk, by rw [show m + h + 1 = m + (h + 1) by ring]; exact h'⟩
    obtain ⟨v, hv, hs, hr⟩ := sqrt_two_mult hM (h := h + 1)
      (hMB.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hm hk' hW
    exact ⟨m + (h + 1), Or.inr (by ring), v, hv, hs, hr⟩
  · obtain ⟨v, hv, hs, hr⟩ := sqrt_two_mult hM hMB hm hk hW
    exact ⟨m + h, Or.inl rfl, v, hv, hs, hr⟩

/-- `M = 7` at width `8`: every five-bit word of `√2` from one premise on `√2 / 7`. -/
theorem seven_all {W : ℕ} (hW : W < 32) :
    ∃ v < 256, SendsG 7 v 8 5 W ∧
      (SmallPen (zM 7) 8 (wk 8 v) →
        ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W) :=
  sqrt_two_mult (M := 7) (h := 3) (m := 5) (by decide) (by norm_num) (by norm_num)
    (by decide) (by norm_num; exact hW)

end NormalNumbers.SqrtTwoRoutes.SqrtTwoMult
