/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindow
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-!
# At least `(√(N − 4) − 3)/2` starts of `11` in `√2` or `3√2` in every prefix of length `N`

An arithmetic counting proof (2026-11-24), formalized.

* Binary weight `wt n` (the digit sum of `n` in base `2`): `wt_shift_add`,
  `wt_add_le` (subadditive), `wt_mul_le` (`wt (a b) ≤ wt a · wt b`).
* `ones_band`: for `N ≥ 4` and `A = ⌊√(18 · 4^N)⌋ = ⌊2^N · 3√2⌋`, `A² = 18·4^N − r` with
  `0 < r < 2^(N+4)`, so bits `N+4, …, 2N−1` of `A²` are ones and `N − 4 ≤ wt (A²)`.
* `wt_floor_eq`: `wt A = 1 + S(N)`, where `S(N)` counts the ones among the first `N` fractional
  bits of `3√2` (`⌊3√2⌋ = 4 = 100₂`).
* `gap_ones` (any real `x`): a window with no `11` in `x` and none in `3x` holds at most three
  ones of `3x`.  By `PairWindow.window_structure`, `x` vanishes on `[a+1, i₀)` and `3x` on
  `[i₀, b)`.  The carry column `col_three` then kills `3x` on `[a+1, i₀−2)`.
* `ones_le_hits` (any real `x`): `S(N) ≤ 4 B(N) + 3`, where `B(N)` counts the starts `n < N`
  of `11` in `x` or in `3x`.
* **`sqrt_two_pair_count`**: `N ≤ (4 B(N) + 4)^2 + 4` for `x = √2`, for every `N`.
* **`sqrt_two_pair_count_two`** (sharper, a 12-cell potential):
  `N ≤ (2 B(N) + 3)^2 + 4`.  `ones_le_two_hits`: `S(N) ≤ 2 B(N) + 2` for every real `x`.  The
  cell `c = ⌊12 fract(2^n x)⌋` moves to `2c` or `2c + 1` mod 12 (`cell_succ`), reads digit
  `(c / 2) mod 2` of `3x`, and certifies a hit when `c ≥ 9` or `c ≡ 3 (mod 4)` (`cell_read`).
  The potential `1,1,1,1,0,0,2,0,0,0,0,0` satisfies all 24 transition inequalities (`pot_step`,
  by `decide`).  The constant is tight on random reals.
* `ElevenShare` (reopen condition) and `eleven_of_share`: if `B(N) ≤ C · (starts of 11 in √2
  alone before N) + C`, then `11` recurs in `√2`.  Numerically `√2` takes 762 of the 1270 pair
  hits below `3000` (share 0.60), so `C = 2` holds there; no proof of it is claimed.

**Weight: a quantitative pair theorem, a disjunction with no single named winner.**  It is
unconditional and uses `x² = 2` (through the ones band of `A²` and `wt (A²) ≤ wt(A)²`) together
with the joint-avoidance structure of the pair.  Neither input alone suffices: an `11`-free
Liouville control has `B(3000) = 4` (`experiments/pair_sqrt_count/check.py`).  So in every prefix
of length `N`, `11` starts in `√2` or `3√2` at least `(√(N − 4) − 3)/2` times.  Hence one fixed
member of the pair has `Ω(√N)` starts along an unbounded sequence of `N`.  It gives no positive
density and does not decide which member wins.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairSqrtCount

open NormalNumbers TriplePin RigidRatio PairWindow MenuCount MenuCoverEleven
open scoped Classical

/-! ## Binary weight -/

/-- Number of one bits of `n`. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_bit (n b : ℕ) (hb : b < 2) : wt (2 * n + b) = wt n + b := by
  rcases Nat.eq_zero_or_pos (2 * n + b) with h0 | hpos
  · have : n = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp [wt]
  · unfold wt
    rw [Nat.digits_def' (by norm_num) hpos]
    have h1 : (2 * n + b) % 2 = b := by omega
    have h2 : (2 * n + b) / 2 = n := by omega
    rw [h1, h2, List.sum_cons]; ring

theorem wt_double (n : ℕ) : wt (2 * n) = wt n := by simpa using wt_bit n 0 (by norm_num)

theorem wt_one : wt 1 = 1 := by
  have h := wt_bit 0 1 (by norm_num)
  rw [wt_zero] at h
  simpa using h

theorem wt_le_one_of_lt_two (b : ℕ) (hb : b < 2) : wt b = b := by
  simpa [wt_zero] using wt_bit 0 b hb

/-- **Concatenation**: `wt (q 2^m + e) = wt q + wt e` for `e < 2^m`. -/
theorem wt_shift_add (q : ℕ) : ∀ (m e : ℕ), e < 2 ^ m → wt (q * 2 ^ m + e) = wt q + wt e
  | 0, e, he => by
    have : e = 0 := by simpa using he
    subst this; simp [wt_zero]
  | (m + 1), e, he => by
    have he' : e / 2 < 2 ^ m := by rw [pow_succ] at he; omega
    have hsplit : q * 2 ^ (m + 1) + e = 2 * (q * 2 ^ m + e / 2) + e % 2 := by
      have : q * 2 ^ (m + 1) = 2 * (q * 2 ^ m) := by ring
      omega
    rw [hsplit, wt_bit _ _ (Nat.mod_lt _ (by norm_num)), wt_shift_add q m (e / 2) he']
    have he2 : e = 2 * (e / 2) + e % 2 := by omega
    conv_rhs => rw [he2, wt_bit _ _ (Nat.mod_lt _ (by norm_num))]
    ring

theorem wt_two_pow_sub_one : ∀ j : ℕ, wt (2 ^ j - 1) = j
  | 0 => by simp [wt_zero]
  | (j + 1) => by
    have h : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    rw [h, wt_bit _ _ (by norm_num), wt_two_pow_sub_one j]

/-- **Subadditivity.** -/
theorem wt_add_le : ∀ (s a b : ℕ), a + b = s → wt (a + b) ≤ wt a + wt b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; simp [wt_zero]
    obtain ⟨a', α, hα, rfl⟩ : ∃ a' α, α < 2 ∧ a = 2 * a' + α := ⟨a / 2, a % 2,
      Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨b', β, hβ, rfl⟩ : ∃ b' β, β < 2 ∧ b = 2 * b' + β := ⟨b / 2, b % 2,
      Nat.mod_lt _ (by norm_num), by omega⟩
    rw [wt_bit _ _ hα, wt_bit _ _ hβ]
    by_cases hc : α + β < 2
    · have e : 2 * a' + α + (2 * b' + β) = 2 * (a' + b') + (α + β) := by ring
      rw [e, wt_bit _ _ hc]
      have := ih (a' + b') (by omega) a' b' rfl
      omega
    · have hα1 : α = 1 := by omega
      have hβ1 : β = 1 := by omega
      subst hα1 hβ1
      have e : 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + (b' + 1)) + 0 := by ring
      rw [e, wt_bit _ _ (by norm_num)]
      have h1 := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl
      have h2 := ih (b' + 1) (by omega) b' 1 rfl
      rw [wt_one] at h2
      omega

theorem wt_add (a b : ℕ) : wt (a + b) ≤ wt a + wt b := wt_add_le _ a b rfl

/-- **Submultiplicativity.** -/
theorem wt_mul_le (a : ℕ) : ∀ b : ℕ, wt (a * b) ≤ wt a * wt b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · subst h0; simp [wt_zero]
    obtain ⟨b', β, hβ, rfl⟩ : ∃ b' β, β < 2 ∧ b = 2 * b' + β := ⟨b / 2, b % 2,
      Nat.mod_lt _ (by norm_num), by omega⟩
    have hlt : b' < 2 * b' + β := by omega
    have e : a * (2 * b' + β) = 2 * (a * b') + β * a := by ring
    rw [e, wt_bit _ _ hβ]
    have h1 := wt_add (2 * (a * b')) (β * a)
    rw [wt_double] at h1
    have h2 := ih b' hlt
    have h3 : wt (β * a) = β * wt a := by interval_cases β <;> simp [wt_zero]
    rw [h3] at h1
    nlinarith

/-! ## The ones band of `A²` -/

/-- `18 · 4^N` is not a perfect square. -/
theorem sq_ne (A T : ℕ) (hT : 0 < T) : A * A ≠ 18 * (T * T) := by
  intro h
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : ((A : ℝ) / (3 * T)) ^ 2 = 2 := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this
    field_simp
    nlinarith [this]
  have hs : Real.sqrt 2 = (A : ℝ) / (3 * T) := by
    rw [← hr, Real.sqrt_sq (by positivity)]
  exact irrational_sqrt_two ⟨(A : ℚ) / (3 * T), by rw [hs]; push_cast; ring⟩

/-- **Bits `N+4, …, 2N−1` of `A²` are ones**, so `N − 4 ≤ wt (A²)`. -/
theorem ones_band (N : ℕ) (hN : 4 ≤ N) :
    N - 4 ≤ wt (Nat.sqrt (18 * 4 ^ N) * Nat.sqrt (18 * 4 ^ N)) := by
  set T := 2 ^ N with hTdef
  have hT : 0 < T := by positivity
  have h4 : 4 ^ N = T * T := by rw [hTdef, ← mul_pow]; norm_num
  rw [h4]
  set A := Nat.sqrt (18 * (T * T))
  have hA1 : A * A ≤ 18 * (T * T) := Nat.sqrt_le _
  have hA2 : 18 * (T * T) < (A + 1) * (A + 1) := Nat.lt_succ_sqrt _
  have hne := sq_ne A T hT
  have hA5 : A < 5 * T := by nlinarith
  set TT := T * T
  set P := 2 ^ (N + 4)
  set M := 2 ^ (N - 4)
  have hP : P = 16 * T := by simp only [P, T]; rw [pow_add]; ring
  have hMP : M * P = TT := by
    simp only [M, P, TT, T]; rw [← pow_add, ← pow_add]; congr 1; omega
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hPTT : P ≤ TT := by rw [← hMP]; exact Nat.le_mul_of_pos_left _ hM1
  have hM1P : (M - 1) * P = TT - P := by rw [Nat.sub_mul, one_mul, hMP]
  -- `A² = 17 · TT + D` with `TT − P ≤ D < TT`
  have h18 : 18 * TT < A * A + 2 * A + 1 := by
    have e : (A + 1) * (A + 1) = A * A + 2 * A + 1 := by ring
    omega
  have hr : 18 * TT - A * A ≤ P := by rw [hP]; omega
  set D := TT - (18 * TT - A * A)
  have hsq : A * A = 17 * TT + D := by
    have : A * A < 18 * TT := lt_of_le_of_ne hA1 hne
    simp only [D]; omega
  have hDlt : D < TT := by
    have : A * A < 18 * TT := lt_of_le_of_ne hA1 hne
    simp only [D]; omega
  have hDge : TT - P ≤ D := by
    simp only [D]; omega
  have hTT2 : TT = 2 ^ (2 * N) := by simp only [TT, T]; rw [← pow_add]; congr 1; omega
  have h1 : wt (A * A) = wt 17 + wt D := by
    rw [hsq, hTT2]; exact wt_shift_add 17 (2 * N) D (by rw [← hTT2]; exact hDlt)
  set e := D - (M - 1) * P
  have hDe : D = (M - 1) * P + e := by simp only [e]; omega
  have he : e < P := by simp only [e]; omega
  have h2 : wt D = wt (M - 1) + wt e := by rw [hDe]; exact wt_shift_add (M - 1) (N + 4) e he
  have h3 : wt (M - 1) = N - 4 := wt_two_pow_sub_one (N - 4)
  omega

/-! ## `wt A` counts the ones of `3√2` -/

/-- The weight of a `k`-bit code is the number of ones among the first `k` digits. -/
theorem wt_code : ∀ (k : ℕ) (z : ℝ),
    wt (code k z).toNat = ∑ i ∈ Finset.range k, digitOf 2 (Int.fract z) i
  | 0, z => by
    have h0 := code_nonneg 0 z; have h1 := code_lt 0 z
    have : code 0 z = 0 := by simp at h1; omega
    simp [this, wt_zero]
  | (k + 1), z => by
    rw [code_succ, Finset.sum_range_succ']
    have hd := digit_lt_two (Int.fract z) 0
    have hc0 := code_nonneg k (2 * z)
    have hc1 := code_lt k (2 * z)
    have hnat : ((digitOf 2 (Int.fract z) 0 : ℤ) * 2 ^ k + code k (2 * z)).toNat =
        digitOf 2 (Int.fract z) 0 * 2 ^ k + (code k (2 * z)).toNat := by
      have e : ((digitOf 2 (Int.fract z) 0 * 2 ^ k + (code k (2 * z)).toNat : ℕ) : ℤ) =
          (digitOf 2 (Int.fract z) 0 : ℤ) * 2 ^ k + code k (2 * z) := by
        push_cast; rw [Int.toNat_of_nonneg hc0]
      rw [← e, Int.toNat_natCast]
    have hlt : (code k (2 * z)).toNat < 2 ^ k := by
      have h := hc1
      rw [← Int.toNat_of_nonneg hc0] at h
      exact_mod_cast h
    rw [hnat, wt_shift_add _ k _ hlt, wt_le_one_of_lt_two _ hd, wt_code k (2 * z)]
    simp only [digit_two_mul, add_comm 1]
    ring

theorem sqrt_eighteen_eq (N : ℕ) :
    (Real.sqrt ((18 * 4 ^ N : ℕ) : ℝ)) = 2 ^ N * (3 * Real.sqrt 2) := by
  have h : ((18 * 4 ^ N : ℕ) : ℝ) = (2 ^ N * (3 * Real.sqrt 2)) ^ 2 := by
    push_cast
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [h, Real.sqrt_sq (by positivity)]

theorem floor_three_sqrt_two : ⌊3 * Real.sqrt 2⌋ = 4 := by
  rw [Int.floor_eq_iff]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> push_cast <;> nlinarith

/-- **`wt A = 1 + S(N)`.** -/
theorem wt_floor_eq (N : ℕ) :
    wt (Nat.sqrt (18 * 4 ^ N)) = 1 + ∑ i ∈ Finset.range N, dg (3 * Real.sqrt 2) i := by
  set z := 3 * Real.sqrt 2 with hzdef
  have hfl : (Nat.sqrt (18 * 4 ^ N) : ℤ) = 4 * 2 ^ N + code N z := by
    rw [← Real.floor_real_sqrt_eq_nat_sqrt, sqrt_eighteen_eq, ← hzdef]
    unfold MenuCount.code
    have hz : z = Int.fract z + 4 := by
      have h := Int.fract_add_floor z
      rw [show ⌊z⌋ = 4 from floor_three_sqrt_two] at h
      push_cast at h; linarith
    conv_lhs => rw [hz]
    rw [show (2 : ℝ) ^ N * (Int.fract z + 4) = 2 ^ N * Int.fract z + ((4 * 2 ^ N : ℤ) : ℝ) by
      push_cast; ring, Int.floor_add_intCast]
    ring
  have hc0 := code_nonneg N z
  have hc1 := code_lt N z
  have hnat : Nat.sqrt (18 * 4 ^ N) = 1 * 2 ^ (N + 2) + (code N z).toNat := by
    have : ((1 * 2 ^ (N + 2) + (code N z).toNat : ℕ) : ℤ) = 4 * 2 ^ N + code N z := by
      push_cast; rw [Int.toNat_of_nonneg hc0, pow_add]; ring
    exact_mod_cast hfl.trans this.symm
  have hlt : (code N z).toNat < 2 ^ (N + 2) := by
    have : (code N z).toNat < 2 ^ N := by
      have h := hc1
      rw [← Int.toNat_of_nonneg hc0] at h
      exact_mod_cast h
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [hnat, wt_shift_add 1 (N + 2) _ hlt, wt_one, wt_code]
  rfl

/-! ## Joint avoidance: a pair-free window holds at most three ones of `3x` -/

/-- `11` starts at `n` in `x` or in `3x`. -/
def Hit (x : ℝ) (n : ℕ) : Prop :=
  (dg x n = 1 ∧ dg x (n + 1) = 1) ∨ (dg (3 * x) n = 1 ∧ dg (3 * x) (n + 1) = 1)

/-- `B(N)`: starts `n < N` of `11` in `x` or `3x` (a position counts once). -/
noncomputable def hits (x : ℝ) (N : ℕ) : ℕ := ∑ n ∈ Finset.range N, if Hit x n then 1 else 0

/-- Ones of `3x` at positions in `[a, b)`. -/
noncomputable def ones3 (x : ℝ) (a b : ℕ) : ℕ := ∑ i ∈ Finset.Ico a b, dg (3 * x) i

/-- **A window with no `11` in `x` or `3x` holds at most three ones of `3x`.** -/
theorem gap_ones (x : ℝ) (a b : ℕ) (hno : ∀ n, a ≤ n → n < b → ¬ Hit x n) :
    ones3 x a b ≤ 3 := by
  rcases le_or_gt b a with hba | hab
  · simp [ones3, Finset.Ico_eq_empty_of_le hba]
  have h1 : ∀ i, a ≤ i → i < a + (b - a) → ¬(dg x i = 1 ∧ dg x (i + 1) = 1) :=
    fun i hi1 hi2 h => hno i hi1 (by omega) (Or.inl h)
  have h3 : ∀ i, a ≤ i → i < a + (b - a) →
      ¬(dg (3 * x) i = 1 ∧ dg (3 * x) (i + 1) = 1) :=
    fun i hi1 hi2 h => hno i hi1 (by omega) (Or.inr h)
  obtain ⟨i₀, hai, hib, hx0, h30⟩ := window_structure x a (b - a) h1 h3
  -- carries vanish on `[a+1, i₀−1)`, so `3x` vanishes on `[a+1, i₀−2)`
  have hc0 : ∀ q, a + 1 ≤ q → q + 1 < i₀ → c3 x q = 0 := by
    intro q hq1 hq2
    have col := col_three x q
    rw [hx0 q hq1 (by omega), hx0 (q + 1) (by omega) hq2] at col
    have := c3_bounds x q; have := c3_bounds x (q + 1)
    have := dg_le (3 * x) q
    push_cast at col
    omega
  have hzero : ∀ i ∈ Finset.Ico a b, i ∉ ({a, i₀ - 2, i₀ - 1} : Finset ℕ) → dg (3 * x) i = 0 := by
    intro i hi hT
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    by_cases hge : i₀ ≤ i
    · exact h30 i hge (by omega)
    · have hq : i + 2 < i₀ := by omega
      have col := col_three x i
      rw [hx0 i (by omega) (by omega), hx0 (i + 1) (by omega) (by omega),
        hc0 i (by omega) (by omega), hc0 (i + 1) (by omega) (by omega)] at col
      push_cast at col
      omega
  unfold ones3
  calc ∑ i ∈ Finset.Ico a b, dg (3 * x) i
      = ∑ i ∈ (Finset.Ico a b).filter (· ∈ ({a, i₀ - 2, i₀ - 1} : Finset ℕ)), dg (3 * x) i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        split_ifs with h
        · rfl
        · exact hzero i hi h
    _ ≤ ∑ i ∈ (Finset.Ico a b).filter (· ∈ ({a, i₀ - 2, i₀ - 1} : Finset ℕ)), 1 :=
        Finset.sum_le_sum fun i _ => dg_le _ _
    _ = ((Finset.Ico a b).filter (· ∈ ({a, i₀ - 2, i₀ - 1} : Finset ℕ))).card := by simp
    _ ≤ ({a, i₀ - 2, i₀ - 1} : Finset ℕ).card :=
        Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ 3 := Finset.card_le_three

/-- **`S(N) ≤ 4 B(N) + 3`**, for every real `x`. -/
theorem ones_le_hits (x : ℝ) : ∀ N, ones3 x 0 N ≤ 4 * hits x N + 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : ∃ n < N, Hit x n
    · set H := (Finset.range N).filter (Hit x)
      have hne : H.Nonempty := by
        obtain ⟨n, hn, hh⟩ := h
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hh⟩⟩
      set h0 := H.max' hne
      have hmem := Finset.mem_filter.mp (H.max'_mem hne)
      have hh0N : h0 < N := Finset.mem_range.mp hmem.1
      have hhit : Hit x h0 := hmem.2
      have hlast : ∀ n, h0 + 1 ≤ n → n < N → ¬ Hit x n := by
        intro n hn1 hn2 hn
        have : n ≤ h0 := H.le_max' n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn2, hn⟩)
        omega
      have hS : ones3 x 0 N = ones3 x 0 h0 + dg (3 * x) h0 + ones3 x (h0 + 1) N := by
        unfold ones3
        rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le h0) hh0N.le,
          Finset.sum_eq_sum_Ico_succ_bot hh0N]
        ring
      have hB : hits x N = hits x h0 + 1 := by
        unfold hits
        rw [← Finset.sum_range_add_sum_Ico _ hh0N.le, Finset.sum_eq_sum_Ico_succ_bot hh0N,
          if_pos hhit]
        have : ∑ n ∈ Finset.Ico (h0 + 1) N, (if Hit x n then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
            rw [if_neg (hlast n hn1 hn2)]
        rw [this]
      have hih := ih h0 hh0N
      have hgap := gap_ones x (h0 + 1) N hlast
      have hd := dg_le (3 * x) h0
      omega
    · push Not at h
      have := gap_ones x 0 N fun n _ hn => h n hn
      omega

/-! ## The square-root count for the pair `√2, 3√2` -/

/-- **`N ≤ (4 B(N) + 4)² + 4`** for `x = √2`, where `B(N)` counts the starts `n < N` of `11`
in `√2` or `3√2`. -/
theorem sqrt_two_pair_count (N : ℕ) : N ≤ (4 * hits (Real.sqrt 2) N + 4) ^ 2 + 4 := by
  rcases lt_or_ge N 4 with hN | hN
  · omega
  have hband := ones_band N hN
  have hmul := wt_mul_le (Nat.sqrt (18 * 4 ^ N)) (Nat.sqrt (18 * 4 ^ N))
  have hw := wt_floor_eq N
  have hS : ∑ i ∈ Finset.range N, dg (3 * Real.sqrt 2) i = ones3 (Real.sqrt 2) 0 N := by
    rw [ones3, Finset.range_eq_Ico]
  rw [hS] at hw
  have hc := ones_le_hits (Real.sqrt 2) N
  rw [hw] at hmul
  have : (1 + ones3 (Real.sqrt 2) 0 N) * (1 + ones3 (Real.sqrt 2) 0 N) ≤
      (4 * hits (Real.sqrt 2) N + 4) * (4 * hits (Real.sqrt 2) N + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

/-! ## What is missing for `√2` alone -/

/-- Starts `n < N` of `11` in `x` itself. -/
noncomputable def elevens (x : ℝ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if dg x n = 1 ∧ dg x (n + 1) = 1 then 1 else 0

/-- **Reopen condition.**  `√2` keeps a fixed share of the pair's hits:
`B(N) ≤ C · (starts of 11 in √2 before N) + C`. -/
def ElevenShare : Prop :=
  ∃ C : ℕ, ∀ N, hits (Real.sqrt 2) N ≤ C * elevens (Real.sqrt 2) N + C

/-- **`ElevenShare` gives `11` in `√2` at arbitrarily late positions.** -/
theorem eleven_of_share (h : ElevenShare) : ∀ M, ∃ n ≥ M, OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  obtain ⟨C, hC⟩ := h
  by_contra! hno
  obtain ⟨M, hM⟩ := hno
  have hel : ∀ N, elevens (Real.sqrt 2) N ≤ M := by
    intro N
    unfold elevens
    calc ∑ n ∈ Finset.range N, (if dg (Real.sqrt 2) n = 1 ∧ dg (Real.sqrt 2) (n + 1) = 1
          then 1 else 0)
        ≤ ∑ n ∈ Finset.range N, (if n < M then 1 else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with h1 h2 <;> try omega
          exfalso
          refine hM n (by omega) fun j hj => ?_
          simp only [List.length_cons, List.length_nil] at hj
          interval_cases j
          · simpa [dg] using h1.1
          · simpa [dg] using h1.2
      _ = ((Finset.range N).filter (· < M)).card := by rw [Finset.sum_boole]; simp
      _ ≤ (Finset.range M).card :=
          Finset.card_le_card fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      _ = M := Finset.card_range M
  set K := C * M + C
  set N := (4 * K + 4) ^ 2 + 5
  have hcount := sqrt_two_pair_count N
  have hK : hits (Real.sqrt 2) N ≤ K := by
    have := Nat.mul_le_mul_left C (hel N)
    have := hC N
    simp only [K]; omega
  have : (4 * hits (Real.sqrt 2) N + 4) ^ 2 ≤ (4 * K + 4) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-! ## The 12-cell potential: `S(N) ≤ 2 B(N) + 2` -/

/-- Digit `i` of `w` is the leading digit of `2^i w`. -/
theorem dg_eq_floor (w : ℝ) (i : ℕ) : (dg w i : ℤ) = ⌊2 * Int.fract (2 ^ i * w)⌋ := by
  induction i generalizing w with
  | zero => simpa [dg] using digit0_eq w
  | succ i ih =>
    have h := digit_two_mul w i
    rw [add_comm 1 i] at h
    change (digitOf 2 (Int.fract w) (i + 1) : ℤ) = _
    rw [← h, show (2 : ℝ) ^ (i + 1) * w = 2 ^ i * (2 * w) by ring]
    exact ih (2 * w)

theorem fract_mul_fract (m : ℕ) (z : ℝ) : Int.fract (m * Int.fract z) = Int.fract (m * z) := by
  have h : (m : ℝ) * Int.fract z = m * z - ((m * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_sub_intCast]

/-- Both digits `n, n+1` of `w` are `1` once `fract (2^n w) ≥ 3/4`. -/
theorem pair_of_ge (w : ℝ) (n : ℕ) (h : 3 / 4 ≤ Int.fract (2 ^ n * w)) :
    dg w n = 1 ∧ dg w (n + 1) = 1 := by
  set f := Int.fract (2 ^ n * w)
  have hf1 := Int.fract_lt_one (2 ^ n * w)
  have h0 : ⌊2 * f⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfr : Int.fract (2 ^ (n + 1) * w) = 2 * f - 1 := by
    rw [show (2 : ℝ) ^ (n + 1) * w = 2 * (2 ^ n * w) by ring, ← fract_two_mul_fract,
      Int.fract, h0]; push_cast; ring
  have e0 := dg_eq_floor w n
  have e1 := dg_eq_floor w (n + 1)
  rw [h0] at e0
  rw [hfr, show ⌊2 * (2 * f - 1)⌋ = 1 by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith] at e1
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1⟩

/-- The cell `⌊12 fract (2^n x)⌋`. -/
noncomputable def cell (x : ℝ) (n : ℕ) : ℕ := ⌊12 * Int.fract (2 ^ n * x)⌋₊

theorem cell_bounds (x : ℝ) (n : ℕ) :
    (cell x n : ℝ) ≤ 12 * Int.fract (2 ^ n * x) ∧ 12 * Int.fract (2 ^ n * x) < cell x n + 1 ∧
      cell x n < 12 := by
  have h0 := Int.fract_nonneg (2 ^ n * x)
  have h1 := Int.fract_lt_one (2 ^ n * x)
  refine ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _, ?_⟩
  have := Nat.floor_le (show 0 ≤ 12 * Int.fract (2 ^ n * x) by positivity)
  have : (cell x n : ℝ) < 12 := by unfold cell; linarith
  exact_mod_cast this

/-- The cell evolves by `c ↦ 2c` or `2c + 1` mod 12. -/
theorem cell_succ (x : ℝ) (n : ℕ) :
    cell x (n + 1) = 2 * cell x n % 12 ∨ cell x (n + 1) = (2 * cell x n + 1) % 12 := by
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  set y := Int.fract (2 ^ n * x)
  set c := cell x n
  have hy : Int.fract (2 ^ (n + 1) * x) = Int.fract (2 * y) := by
    rw [fract_two_mul_fract, show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring]
  have hc' : cell x (n + 1) = ⌊12 * Int.fract (2 * y)⌋₊ := by unfold cell; rw [hy]
  have hy0 := Int.fract_nonneg (2 ^ n * x)
  rcases lt_or_ge c 6 with h6 | h6
  · have hc6 : (c : ℝ) + 1 ≤ 6 := by exact_mod_cast h6
    have hfr : Int.fract (2 * y) = 2 * y := Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩
    rw [hc', hfr]
    have hlo : ((2 * c : ℕ) : ℝ) ≤ 12 * (2 * y) := by push_cast; linarith
    have hhi : 12 * (2 * y) < ((2 * c : ℕ) : ℝ) + 2 := by push_cast; linarith
    rcases lt_or_ge (12 * (2 * y)) (((2 * c : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [Nat.floor_eq_iff (by positivity)]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hlo, hm⟩
    · right
      rw [Nat.floor_eq_iff (by positivity), Nat.mod_eq_of_lt (by omega)]
      push_cast at hm hhi ⊢; constructor <;> linarith
  · have hc6 : (6 : ℝ) ≤ c := by exact_mod_cast h6
    have hc12 : (c : ℝ) < 12 := by exact_mod_cast a3
    have hy1 := Int.fract_lt_one (2 ^ n * x)
    have hfl : ⌊2 * y⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (2 * y) = 2 * y - 1 := by rw [Int.fract, hfl]; push_cast; ring
    rw [hc', hfr]
    have hlo : ((2 * c - 12 : ℕ) : ℝ) ≤ 12 * (2 * y - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hhi : 12 * (2 * y - 1) < ((2 * c - 12 : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hm1 : 2 * c % 12 = 2 * c - 12 := by omega
    have hm2 : (2 * c + 1) % 12 = 2 * c - 12 + 1 := by omega
    rcases lt_or_ge (12 * (2 * y - 1)) (((2 * c - 12 : ℕ) : ℝ) + 1) with hm | hm
    · left
      rw [hm1, Nat.floor_eq_iff (by linarith)]; exact ⟨hlo, hm⟩
    · right
      rw [hm2, Nat.floor_eq_iff (by linarith)]
      push_cast at hm hhi ⊢; constructor <;> linarith

/-- The cell reads the digit of `3x` and detects a hit. -/
theorem cell_read (x : ℝ) (n : ℕ) :
    dg (3 * x) n = cell x n / 2 % 2 ∧ (9 ≤ cell x n ∨ cell x n % 4 = 3 → Hit x n) := by
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  set y := Int.fract (2 ^ n * x)
  set c := cell x n
  have hy0 := Int.fract_nonneg (2 ^ n * x)
  have h3 : Int.fract (2 ^ n * (3 * x)) = Int.fract (3 * y) := by
    rw [show (3 : ℝ) * y = ((3 : ℕ) : ℝ) * y by norm_num, fract_mul_fract]
    push_cast; ring_nf
  set q := c / 4
  set s := c % 4
  have hcs : c = 4 * q + s := by omega
  have hs : s < 4 := Nat.mod_lt _ (by norm_num)
  have hcR : (c : ℝ) = 4 * q + s := by exact_mod_cast hcs
  have hsR : (s : ℝ) ≤ 3 := by exact_mod_cast (show s ≤ 3 by omega)
  have hfl3 : ⌊3 * y⌋ = q := by
    rw [Int.floor_eq_iff]; push_cast
    have : (0 : ℝ) ≤ s := by positivity
    constructor <;> nlinarith
  have hfr3 : Int.fract (3 * y) = 3 * y - q := by rw [Int.fract, hfl3]; push_cast; ring
  refine ⟨?_, fun h => ?_⟩
  · have e := dg_eq_floor (3 * x) n
    rw [h3, hfr3] at e
    have hsc : c / 2 % 2 = s / 2 := by omega
    rw [hsc]
    have hs0 : (0 : ℝ) ≤ s := by positivity
    rcases (show s / 2 = 0 ∨ s / 2 = 1 by omega) with h0 | h1
    · have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
      rw [show ⌊2 * (3 * y - q)⌋ = 0 by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith] at e
      rw [h0]; exact_mod_cast e
    · have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      rw [show ⌊2 * (3 * y - q)⌋ = 1 by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith] at e
      rw [h1]; exact_mod_cast e
  · rcases h with h9 | h3m
    · left
      have : (9 : ℝ) ≤ c := by exact_mod_cast h9
      exact pair_of_ge x n (by linarith)
    · right
      have hs3 : (s : ℝ) = 3 := by exact_mod_cast h3m
      refine pair_of_ge (3 * x) n ?_
      rw [h3, hfr3]; linarith

/-- The potential, `P(0..11) = 1,1,1,1,0,0,2,0,0,0,0,0`. -/
def pot (c : ℕ) : ℕ := if c < 4 then 1 else if c = 6 then 2 else 0

/-- **The 24-entry certificate.** -/
theorem pot_step (c c' : ℕ) (hc : c < 12) (hc' : c' = 2 * c % 12 ∨ c' = (2 * c + 1) % 12) :
    c / 2 % 2 + pot c' ≤ 2 * (if 9 ≤ c ∨ c % 4 = 3 then 1 else 0) + pot c := by
  interval_cases c <;> rcases hc' with rfl | rfl <;> decide

/-- **`S(N) ≤ 2 B(N) + 2` for every real `x`.** -/
theorem ones_le_two_hits (x : ℝ) (N : ℕ) : ones3 x 0 N ≤ 2 * hits x N + 2 := by
  have key : ∀ N, ones3 x 0 N + pot (cell x N) ≤ 2 * hits x N + pot (cell x 0) := by
    intro N
    induction N with
    | zero => simp [ones3, hits]
    | succ N ih =>
      have hstep := pot_step (cell x N) (cell x (N + 1)) (cell_bounds x N).2.2 (cell_succ x N)
      obtain ⟨hread, hhit⟩ := cell_read x N
      have hind : (if 9 ≤ cell x N ∨ cell x N % 4 = 3 then 1 else 0) ≤
          (if Hit x N then 1 else 0) := by
        split_ifs with h1 h2 <;> first | omega | exact absurd (hhit h1) h2
      have hS : ones3 x 0 (N + 1) = ones3 x 0 N + dg (3 * x) N := by
        unfold ones3; rw [Finset.sum_Ico_succ_top (Nat.zero_le N)]
      have hB : hits x (N + 1) = hits x N + (if Hit x N then 1 else 0) := by
        unfold hits; rw [Finset.sum_range_succ]
      rw [hS, hB, hread]
      omega
  have := key N
  have hp : pot (cell x 0) ≤ 2 := by unfold pot; split_ifs <;> omega
  omega

/-- **The sharper count: `N ≤ (2 B(N) + 3)² + 4`** for `x = √2`. -/
theorem sqrt_two_pair_count_two (N : ℕ) : N ≤ (2 * hits (Real.sqrt 2) N + 3) ^ 2 + 4 := by
  rcases lt_or_ge N 4 with hN | hN
  · omega
  have hband := ones_band N hN
  have hmul := wt_mul_le (Nat.sqrt (18 * 4 ^ N)) (Nat.sqrt (18 * 4 ^ N))
  have hw := wt_floor_eq N
  have hS : ∑ i ∈ Finset.range N, dg (3 * Real.sqrt 2) i = ones3 (Real.sqrt 2) 0 N := by
    rw [ones3, Finset.range_eq_Ico]
  rw [hS] at hw
  have hc := ones_le_two_hits (Real.sqrt 2) N
  rw [hw] at hmul
  have : (1 + ones3 (Real.sqrt 2) 0 N) * (1 + ones3 (Real.sqrt 2) 0 N) ≤
      (2 * hits (Real.sqrt 2) N + 3) * (2 * hits (Real.sqrt 2) N + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

end NormalNumbers.SqrtTwoRoutes.PairSqrtCount
