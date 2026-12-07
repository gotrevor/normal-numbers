/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuCoverWord

/-!
# Grid translates: almost every `x + j/(2^k - 1)` has any fixed word infinitely often

A set-version answer to "can a set of algebraic numbers give a foothold".  Fix any real `x` and `Q = 2^k - 1`, and look at the `Q` translates
`x + j/Q`, `j < Q`.

* `code_injective_grid`: for every start `N`, the `k`-bit codes of `2^N (x + j/Q)` are pairwise
  distinct.  `Q` is odd, so doubling permutes the grid `j/Q mod 1`, and distinct grid points are at
  least `1/Q > 2^(-k)` apart, so no two share a length-`k` dyadic cylinder.
* `card_exceptional_le`: if avoiding a pattern from `N` on forces the code of `2^N z` into a set
  `A`, then at most `|A|` translates avoid the pattern from some point on.  One common `N` past
  every exceptional translate's last occurrence injects the exceptions into `A`.
* **`card_exceptional_word_le`**: for a binary word `W` of length `L` and `Q = 2^(qL) - 1`, at
  most `(2^L - 1)^q` of the `Q` translates fail to contain `W` infinitely often.
* **`card_exceptional_eleven_le`**: for `11` and `Q = 2^k - 1`, at most `F(k+2)` exceptions.
* **`sqrt_two_grid_eleven`**: at least `879` of the `1023` irrational numbers `√2 + j/1023`
  contain `11` infinitely often.
* **`word_grid`** (re-homed): with `a = 2^|W|` and `Q = a^(a r) - 1`, at most `Q/2^r`
  translates are exceptional, for a grid depending only on the word length.

**Weight: a positive set theorem for the widened question; no individual member selected.**
The exceptional fraction is at most `(2^L - 1)^q / (2^(qL) - 1)`, which tends to `0`, so for
each fixed word the share of grid translates of `√2` in which it recurs tends to one.  A finite
menu of words follows by a union bound.  It names no particular winning `j`, does not touch
`√2` itself (`j = 0`), and gives
no disjunctivity or normality.  It works for any real `x`; choosing `x = √2` only makes every
member an explicit quadratic irrational.  The argument is a pigeonhole on cylinders and uses no
arithmetic of `√2`.  No literature priority is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.GridTranslates

open NormalNumbers NormalNumbers.SqrtTwoRoutes.MenuCount
open NormalNumbers.SqrtTwoRoutes.MenuCoverEleven NormalNumbers.SqrtTwoRoutes.MenuCoverWord
open scoped Classical

/-- `2^k - 1` is coprime to every power of `2`. -/
theorem isCoprime_grid (k N Q : ℕ) (hk : 1 ≤ k) (hQ : Q + 1 = 2 ^ k) :
    IsCoprime (Q : ℤ) ((2 : ℤ) ^ N) := by
  refine IsCoprime.pow_right ⟨-1, 2 ^ (k - 1), ?_⟩
  have hq : (Q : ℤ) + 1 = 2 ^ k := by exact_mod_cast hQ
  have : (2 : ℤ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  linarith

/-- **Grid points have distinct `k`-bit codes after any number of doublings.** -/
theorem code_injective_grid (x : ℝ) (k N Q : ℕ) (hk : 1 ≤ k) (hQ : Q + 1 = 2 ^ k) {i j : ℕ}
    (hi : i < Q) (hj : j < Q)
    (h : code k ((2 : ℝ) ^ N * (x + i / Q)) = code k ((2 : ℝ) ^ N * (x + j / Q))) : i = j := by
  unfold MenuCount.code at h
  set zi := (2 : ℝ) ^ N * (x + i / Q)
  set zj := (2 : ℝ) ^ N * (x + j / Q)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQk : (Q : ℝ) + 1 = 2 ^ k := by exact_mod_cast hQ
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at hlt
  set D : ℤ := 2 ^ N * ((i : ℤ) - j) - Q * (⌊zi⌋ - ⌊zj⌋)
  have hD : (Q : ℝ) * (Int.fract zi - Int.fract zj) = D := by
    simp only [D, Int.fract, zi, zj]; push_cast; field_simp; ring
  by_cases h0 : D = 0
  · have hdvd : (Q : ℤ) ∣ 2 ^ N * ((i : ℤ) - j) :=
      ⟨⌊zi⌋ - ⌊zj⌋, by simp only [D] at h0; linarith⟩
    have hdvd' := (isCoprime_grid k N Q hk hQ).dvd_of_dvd_mul_left hdvd
    have habs : |(i : ℤ) - j| < Q := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd' habs
    omega
  · have h1 : (1 : ℝ) ≤ |(D : ℝ)| := by
      have : (1 : ℤ) ≤ |D| := Int.one_le_abs h0
      exact_mod_cast this
    rw [← hD, abs_mul, abs_of_pos hQpos] at h1
    have hnn := abs_nonneg (Int.fract zi - Int.fract zj)
    nlinarith

/-- **Counting exceptions.**  If avoidance of the pattern `P` from `N` on forces the code of
`2^N z` into `A`, at most `|A|` grid translates avoid `P` from some point on. -/
theorem card_exceptional_le (x : ℝ) (k Q : ℕ) (hk : 1 ≤ k) (hQ : Q + 1 = 2 ^ k)
    (P : ℝ → ℕ → Prop) (A : Finset ℤ)
    (hA : ∀ (z : ℝ) (N : ℕ), (∀ n ≥ N, ¬ P z n) → code k ((2 : ℝ) ^ N * z) ∈ A) :
    ((Finset.range Q).filter fun j : ℕ => ¬ ∀ N, ∃ n ≥ N, P (x + j / Q) n).card ≤ A.card := by
  set E := (Finset.range Q).filter fun j : ℕ => ¬ ∀ N, ∃ n ≥ N, P (x + j / Q) n
  have hE : ∀ j ∈ E, ∃ N, ∀ n ≥ N, ¬ P (x + j / Q) n := by
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    push Not at this
    exact this
  choose! Nf hNf using hE
  set N := E.sup Nf
  refine Finset.card_le_card_of_injOn (fun j : ℕ => code k ((2 : ℝ) ^ N * (x + j / Q)))
    (fun j hj => hA _ N fun n hn => hNf j hj n ((Finset.le_sup hj).trans hn)) ?_
  intro i hi j hj hij
  exact code_injective_grid x k N Q hk hQ
    (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij

/-- **Any fixed word: at most `(2^L - 1)^q` of the `2^(qL) - 1` translates are exceptional.** -/
theorem card_exceptional_word_le (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2)
    (hL : 1 ≤ W.length) (q Q : ℕ) (hq : 1 ≤ q) (hQ : Q + 1 = 2 ^ (q * W.length)) :
    ((Finset.range Q).filter fun j : ℕ =>
      ¬ ∀ N, ∃ n ≥ N, OccursAt 2 (x + j / Q) W n).card ≤ (2 ^ W.length - 1) ^ q := by
  set L := W.length
  set v : ℤ := (blockNatVal 2 W : ℤ)
  have hv : v ∈ Finset.Ico (0 : ℤ) (2 ^ L) := by
    refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
    have := blockNatVal_lt 2 W hW
    simp only [v, L]
    exact_mod_cast this
  refine (card_exceptional_le x (q * L) Q (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))) hQ (fun z n => OccursAt 2 z W n)
    (avoidBlocks L v q) ?_).trans
    (card_avoidBlocks L v hv q)
  intro z N hno
  refine code_mem_avoidBlocks L v q _ fun j _ hc => hno (N + j * L) (by omega) ?_
  rw [occursAt_iff_code z W hW]
  rw [show (2 : ℝ) ^ (N + j * L) * z = 2 ^ (j * L) * (2 ^ N * z) by rw [pow_add]; ring]
  exact hc

/-- No `11` from `N` on puts the `k`-bit code of `2^N z` in `free11 k`. -/
theorem code_mem_free11_of_avoid (k : ℕ) (z : ℝ) (N : ℕ)
    (hno : ∀ n ≥ N, ¬ OccursAt 2 z [1, 1] n) : code k ((2 : ℝ) ^ N * z) ∈ free11 k := by
  refine code_mem_free11 k _ fun i _ hc => hno (N + i) (by omega) fun j hj => ?_
  have hfr : Int.fract ((2 : ℝ) ^ N * z) = orbit 2 (Int.fract z) N := by
    unfold orbit
    rw [mul_comm, Nat.cast_ofNat]
    have h : z * 2 ^ N = Int.fract z * 2 ^ N + ((⌊z⌋ * 2 ^ N : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [h, Int.fract_add_intCast]
  simp only [List.length_cons, List.length_nil] at hj
  rw [hfr] at hc
  simp only [digitOf_orbit 2 le_rfl _ (Int.fract_nonneg z)] at hc
  interval_cases j
  · simpa using hc.1
  · simpa [add_assoc] using hc.2

/-- **`11`: at most `F(k+2)` of the `2^k - 1` translates are exceptional.** -/
theorem card_exceptional_eleven_le (x : ℝ) (k Q : ℕ) (hk : 1 ≤ k) (hQ : Q + 1 = 2 ^ k) :
    ((Finset.range Q).filter fun j : ℕ =>
      ¬ ∀ N, ∃ n ≥ N, OccursAt 2 (x + j / Q) [1, 1] n).card ≤ Nat.fib (k + 2) :=
  (card_exceptional_le x k Q hk hQ (fun z n => OccursAt 2 z [1, 1] n) (free11 k) fun z N hno =>
    code_mem_free11_of_avoid k z N hno).trans (card_free11 k)

/-- **At least `879` of the `1023` irrationals `√2 + j/1023` contain `11` infinitely often.** -/
theorem sqrt_two_grid_eleven :
    (∀ j : ℕ, Irrational (Real.sqrt 2 + j / 1023)) ∧
    879 ≤ ((Finset.range 1023).filter fun j : ℕ =>
      ∀ N, ∃ n ≥ N, OccursAt 2 (Real.sqrt 2 + j / (1023 : ℕ)) [1, 1] n).card := by
  refine ⟨fun j => ?_, ?_⟩
  · have : (j : ℝ) / 1023 = ((j / 1023 : ℚ) : ℝ) := by push_cast; ring
    rw [this]
    exact irrational_sqrt_two.add_ratCast _
  · have hex := card_exceptional_eleven_le (Real.sqrt 2) 10 1023 (by norm_num) (by norm_num)
    have hfib : Nat.fib 12 = 144 := by decide
    rw [show 10 + 2 = 12 from rfl, hfib] at hex
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range 1023)
      (fun j : ℕ => ∀ N, ∃ n ≥ N, OccursAt 2 (Real.sqrt 2 + j / (1023 : ℕ)) [1, 1] n)
    rw [Finset.card_range] at hsum
    omega

/-! ## A word-length-only grid with exception share at most `2^(-r)` (`word_grid`) -/

theorem binomial_lower (d n : ℕ) : d ^ (n + 1) + (n + 1) * d ^ n ≤ (d + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc d ^ (n + 2) + (n + 2) * d ^ (n + 1)
        ≤ (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) := by
          rw [pow_succ d (n + 1), pow_succ d n]; nlinarith only [Nat.zero_le ((n + 1) * d ^ n)]
      _ ≤ (d + 1) ^ (n + 1) * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = (d + 1) ^ (n + 2) := by rw [pow_succ (d + 1) (n + 1)]

/-- `2 (a - 1)^a < a^a` for `a ≥ 2`. -/
theorem doubling_bound (a : ℕ) (ha : 2 ≤ a) : 2 * (a - 1) ^ a < a ^ a := by
  obtain ⟨d, hd⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  have hp : 0 < d ^ d := pow_pos (by omega) _
  have h := binomial_lower d d
  subst a
  simp only [Nat.add_sub_cancel] at *
  rw [pow_succ d d] at h ⊢
  nlinarith

/-- **A grid depending only on `|W|` and `r`.**  With `a = 2^|W|` and `Q = a^(a r) - 1`, at most
`Q / 2^r` of the translates `x + j/Q` fail to contain `W` infinitely often.  The same `Q` serves
every word of the same length. -/
theorem word_grid (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (r : ℕ) (hr : 0 < r) :
    let a := 2 ^ W.length
    let Q := a ^ (a * r) - 1
    2 ^ r * ((Finset.range Q).filter fun j : ℕ =>
      ¬ ∀ N, ∃ n ≥ N, OccursAt 2 (x + j / Q) W n).card ≤ Q := by
  dsimp only
  set a := 2 ^ W.length
  set Q := a ^ (a * r) - 1
  by_cases hL : W.length = 0
  · have hq : Q = 0 := by simp [Q, a, hL]
    simp [hq]
  have ha : 2 ≤ a :=
    Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self _ (by omega : W.length ≠ 0))
  have hq : Q + 1 = 2 ^ ((a * r) * W.length) := by
    simp only [Q, a]
    rw [← pow_mul]
    have hp := pow_pos (by decide : 0 < 2) (W.length * (2 ^ W.length * r))
    rw [Nat.sub_add_cancel (by omega), Nat.mul_comm W.length]
  have hbad := card_exceptional_word_le x W hW (by omega) (a * r) Q
    (Nat.mul_pos (by omega) hr) hq
  have hpow : (2 * (a - 1) ^ a) ^ r < (a ^ a) ^ r :=
    Nat.pow_lt_pow_left (doubling_bound a ha) (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hprod := Nat.mul_le_mul_left (2 ^ r) hbad
  exact hprod.trans (show 2 ^ r * (a - 1) ^ (a * r) ≤ Q by simp only [Q]; omega)

end NormalNumbers.SqrtTwoRoutes.GridTranslates
