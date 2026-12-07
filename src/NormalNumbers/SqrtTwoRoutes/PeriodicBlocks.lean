/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence
import NormalNumbers.KickedOrbit

/-!
# Boundedly many periodic blocks cannot fill a multiplicative window

The dictionary-free core of the zero-entropy generalization of
`LocalDisjunction.algebraic_disj`.  Write `d j = digitOf 2 (fract x) j` and `x_j = fract (2^j x)`.

* `same_half_close`: if `x_s, x_{s'}` lie in the same half at each of the next `k` steps, then
  `|x_s - x_{s'}| < 2^-k`.
* `shift_sep`: `Sep x C e`, `1 ≤ p` give `C / 2^((s+p) e) ≤ |x_{s+p} - x_s|`, via
  `q = 2^(s+p) - 2^s`, `q x - (⌊2^(s+p) x⌋ - ⌊2^s x⌋) = x_{s+p} - x_s`.  The shadowed rational has
  denominator `(2^p - 1) 2^s`, depending on the block's own start `s`.
* `PerBlock x p s s'`: `d j = d (j + p)` whenever `s ≤ j`, `j + p < s'` (digits `p`-periodic on
  `[s, s')`; vacuous when `s' ≤ s + p`, so every short block is periodic).
* **`block_bound`**: `Sep x C e`, `2^L C ≥ 1`, `1 ≤ p`, `PerBlock x p s s'` give
  `s' ≤ s + p + (s + p) e + L`.
* **`chain_bound`**: if `[b 0, b 1), …, [b (M-1), b M)` are each `PerBlock` with a period in
  `[1, P]` and `e ≥ 1`, then `b M + K ≤ (e+1)^M (b 0 + K)`, `K = (e+1) P + L`.  The bound must
  compound: each block's length is controlled by its start, not by `b 0`.
* **`algebraic_blocks`**: for every algebraic irrational `x` and all `M P` there are `A B` such that
  no window `[n, E)` with `A n + B ≤ E` splits into `M` consecutive blocks each having a period
  `≤ P`.

Scope.  Elementary (Liouville per block, then chaining); no novelty claimed.  The step from a
zero-entropy forbidden dictionary to boundedly many periodic blocks (the SCC decomposition of the
avoidance graph) is NOT formalized here.  Nothing about `11` alone: its avoidance shift has positive
entropy, and its words are not near rationals.
-/

namespace NormalNumbers.SqrtTwoRoutes.PeriodicBlocks

open NormalNumbers NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence

/-- The binary digit at `j` is `0` iff `x_j < 1/2`. -/
lemma digit_eq_zero_iff (x : ℝ) (j : ℕ) : digitOf 2 (Int.fract x) j = 0 ↔ orb x j < 1 / 2 := by
  have h := digitOf_fract_eq_floor_mul_orbit 2 le_rfl x j
  have ho : orbit 2 x j = orb x j := by unfold orbit orb; norm_num [mul_comm]
  rw [ho] at h
  have h0 : 0 ≤ orb x j := Int.fract_nonneg _
  have h1 : orb x j < 1 := Int.fract_lt_one _
  constructor
  · intro hd
    rw [hd] at h
    have := Int.floor_eq_iff.1 h.symm
    push_cast at this; linarith [this.2]
  · intro hlt
    have hf : ⌊(2 : ℝ) * orb x j⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    push_cast at h
    rw [hf] at h; exact_mod_cast h

/-- Two digits agree iff the orbit points lie in the same half. -/
lemma digit_eq_iff (x : ℝ) (i j : ℕ) :
    digitOf 2 (Int.fract x) i = digitOf 2 (Int.fract x) j ↔ (orb x i < 1 / 2 ↔ orb x j < 1 / 2) := by
  have hi : digitOf 2 (Int.fract x) i < 2 := Nat.mod_lt _ (by norm_num)
  have hj : digitOf 2 (Int.fract x) j < 2 := Nat.mod_lt _ (by norm_num)
  rw [← digit_eq_zero_iff, ← digit_eq_zero_iff]
  omega

/-- **Same halves for `k` steps ⇒ within `2^-k`.** -/
lemma same_half_close (x : ℝ) :
    ∀ k s s' : ℕ, (∀ t < k, (orb x (s + t) < 1 / 2 ↔ orb x (s' + t) < 1 / 2)) →
      |orb x s - orb x s'| < (1 / 2) ^ k
  | 0, s, s', _ => by
    have := Int.fract_nonneg (2 ^ s * x); have := Int.fract_lt_one (2 ^ s * x)
    have := Int.fract_nonneg (2 ^ s' * x); have := Int.fract_lt_one (2 ^ s' * x)
    unfold orb; rw [pow_zero, abs_lt]; constructor <;> linarith
  | k + 1, s, s', h => by
    have ih := same_half_close x k (s + 1) (s' + 1) fun t ht => by
      have := h (t + 1) (by omega)
      rwa [show s + (t + 1) = s + 1 + t by ring, show s' + (t + 1) = s' + 1 + t by ring] at this
    have h0 := h 0 (by omega)
    simp only [add_zero] at h0
    have hdiff : orb x (s + 1) - orb x (s' + 1) = 2 * (orb x s - orb x s') := by
      by_cases hs : orb x s < 1 / 2
      · rw [orb_succ_lo hs, orb_succ_lo (h0.1 hs)]; ring
      · have hs' : ¬ orb x s' < 1 / 2 := fun c => hs (h0.2 c)
        rw [orb_succ_hi (not_lt.1 hs), orb_succ_hi (not_lt.1 hs')]; ring
    rw [hdiff, abs_mul, abs_two] at ih
    rw [pow_succ]; linarith

/-- **The shadowed rational at a shift `p`**: `C / 2^((s+p) e) ≤ |x_{s+p} - x_s|`. -/
lemma shift_sep {x C : ℝ} {e : ℕ} (hC : 0 < C) (hsep : Sep x C e) {p : ℕ} (hp : 1 ≤ p) (s : ℕ) :
    C / (2 : ℝ) ^ ((s + p) * e) ≤ |orb x (s + p) - orb x s| := by
  have hle : 2 ^ s < 2 ^ (s + p) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set q : ℕ := 2 ^ (s + p) - 2 ^ s
  have hq : 0 < q := by omega
  have hqR : (q : ℝ) = 2 ^ (s + p) - 2 ^ s := by
    simp only [q]; rw [Nat.cast_sub hle.le]; push_cast; ring
  have h := hsep q hq (⌊2 ^ (s + p) * x⌋ - ⌊2 ^ s * x⌋)
  have hid : (q : ℝ) * x - ((⌊2 ^ (s + p) * x⌋ - ⌊2 ^ s * x⌋ : ℤ) : ℝ) =
      orb x (s + p) - orb x s := by
    rw [hqR]; unfold orb; rw [Int.fract, Int.fract]; push_cast; ring
  rw [hid] at h
  have hq1 : (q : ℝ) ≤ 2 ^ (s + p) := by rw [hqR]; linarith [pow_pos (two_pos (α := ℝ)) s]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqe : (q : ℝ) ^ e ≤ (2 : ℝ) ^ ((s + p) * e) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hq0.le hq1 e
  calc C / (2 : ℝ) ^ ((s + p) * e) ≤ C / (q : ℝ) ^ e :=
        div_le_div_of_nonneg_left hC.le (by positivity) hqe
    _ ≤ _ := h

/-- Digits `p`-periodic on `[s, s')`. -/
def PerBlock (x : ℝ) (p s s' : ℕ) : Prop :=
  ∀ j, s ≤ j → j + p < s' → digitOf 2 (Int.fract x) j = digitOf 2 (Int.fract x) (j + p)

/-- **A periodic block has length bounded by its start**: `s' ≤ s + p + (s + p) e + L`. -/
theorem block_bound {x C : ℝ} {e L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C)
    (hsep : Sep x C e) {p s s' : ℕ} (hp : 1 ≤ p) (hb : PerBlock x p s s') :
    s' ≤ s + p + (s + p) * e + L := by
  by_contra hc
  push Not at hc
  set k := s' - s - p
  have hk : (s + p) * e + L + 1 ≤ k := by omega
  have hclose := same_half_close x k s (s + p) fun t ht => by
    have := (digit_eq_iff x (s + t) (s + t + p)).1 (hb (s + t) (by omega) (by omega))
    rwa [show s + p + t = s + t + p by ring]
  have hsh := shift_sep hC hsep hp s
  rw [abs_sub_comm] at hsh
  have hlt : C / (2 : ℝ) ^ ((s + p) * e) < (1 / 2) ^ k := lt_of_le_of_lt hsh hclose
  have h2k : (2 : ℝ) ^ ((s + p) * e) * 2 ^ (L + 1) ≤ 2 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < 2 ^ ((s + p) * e) := by positivity
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ hpos, one_div_pow, div_mul_eq_mul_div, one_mul, lt_div_iff₀ hpk] at hlt
  have : (2 : ℝ) ^ (L + 1) * C = 2 * (2 ^ L * C) := by rw [pow_succ]; ring
  nlinarith

/-- **Chaining**: `M` consecutive periodic blocks with periods in `[1, P]` end before
`(e+1)^M (b 0 + K) - K`, `K = (e+1) P + L`. -/
theorem chain_bound {x C : ℝ} {e L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C) (he : 1 ≤ e)
    (hsep : Sep x C e) {P : ℕ} (b pr : ℕ → ℕ) :
    ∀ M : ℕ, (∀ i < M, 1 ≤ pr i ∧ pr i ≤ P ∧ PerBlock x (pr i) (b i) (b (i + 1))) →
      b M + ((e + 1) * P + L) ≤ (e + 1) ^ M * (b 0 + ((e + 1) * P + L))
  | 0, _ => by simp
  | M + 1, h => by
    have ih := chain_bound hC hL he hsep b pr M fun i hi => h i (by omega)
    obtain ⟨h1, h2, h3⟩ := h M (by omega)
    have hb := block_bound hC hL hsep h1 h3
    set K := (e + 1) * P + L
    have hstep : b (M + 1) + K ≤ (e + 1) * (b M + K) := by
      have e1 : (b M + pr M) * e ≤ b M * e + P * e := by
        rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right e h2) _
      have e2 : (e + 1) * (b M + K) = b M * e + b M + (e * K + K) := by ring
      have e3 : K ≤ e * K := Nat.le_mul_of_pos_left K (by omega)
      have e4 : P + P * e + L ≤ K := by simp only [K]; nlinarith
      omega
    calc b (M + 1) + K ≤ (e + 1) * (b M + K) := hstep
      _ ≤ (e + 1) * ((e + 1) ^ M * (b 0 + K)) := Nat.mul_le_mul_left _ ih
      _ = (e + 1) ^ (M + 1) * (b 0 + K) := by ring

/-- **Every algebraic irrational**: for all `M P` there are `A B` such that no window `[n, E)` with
`E ≥ A n + B` is a concatenation of `M` blocks each `p`-periodic for some `p ∈ [1, P]`. -/
theorem algebraic_blocks {x : ℝ} (hx : Irrational x) (ha : IsAlgebraic ℚ x) (M P : ℕ) :
    ∃ A B : ℕ, ∀ b pr : ℕ → ℕ,
      (∀ i < M, 1 ≤ pr i ∧ pr i ≤ P ∧ PerBlock x (pr i) (b i) (b (i + 1))) →
      b M < A * b 0 + B := by
  obtain ⟨C, hC, e, he, hsep⟩ := sep_of_algebraic hx ha
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / C) (by norm_num : (1 : ℝ) < 2)
  have hl : 1 ≤ (2 : ℝ) ^ L * C := ((div_lt_iff₀ hC).mp hL).le
  refine ⟨(e + 1) ^ M, (e + 1) ^ M * ((e + 1) * P + L) + 1, fun b pr h => ?_⟩
  have := chain_bound hC hl he hsep b pr M h
  have e1 : (e + 1) ^ M * (b 0 + ((e + 1) * P + L)) =
      (e + 1) ^ M * b 0 + (e + 1) ^ M * ((e + 1) * P + L) := by ring
  omega

end NormalNumbers.SqrtTwoRoutes.PeriodicBlocks
