/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BBCPProof

/-!
# A one-sided cap on every late `k`-window forces a density deficit `≳ N^(1/d)` 🧮

Let `x` be an irrational algebraic number of degree `≤ d`, and
suppose every window of `k` consecutive digits from position `M` on holds at most `p` ones.
Then for some `c > 0` and all large `N`:  `k S_x(N) + c N^(1/d) ≤ p N`.

Finite proof.  `a m = dg x (M + m)`, window sums `W n = Σ_{r<k} a (n+r) ≤ p`,
deficits `d n = p - W n ≥ 0`, and `T n = p - Σ_{r<k} θ (M+n+r)` (`θ = orb x`).

* `T_rec`: `2 T n = d n + T (n+1)` (from `2θ_m = dg_m + θ_(m+1)`).
* `T_nonneg`: `0 ≤ T n` (iterate: `2^J T n ≥ T (n+J) ≥ -k`), and `T n ≤ p`.
* `ones_of_split`: `2^N Z = A + τ`, `0 ≤ τ ≤ p` give `onesCount Z N ≤ wt A + p`; with
  `A = Acc N = Σ_{n<N} d n 2^(N-1-n)` (`two_pow_T`) and `wt_acc_le` (`wt (Acc N) ≤ Σ d n`):
  `onesCount (T 0) N ≤ Σ_{n<N} d n + p`.
* Sliding windows: `k S_y(N) ≤ Σ_{n<N} W n + k²`, and `S_x(N) ≤ S_y(N) + M`.
* `T 0 = integer - (2^k - 1) 2^M x`, so `onesCount (T 0) = onesCount (-(H x))`, and
  `BBCPProof.bbcpOnes` at `fract (H (-x))` gives the lower bound.
* **`window_deficit`**.  `no_run_deficit`: eventual absence of `1^k` (`p = k - 1`) gives
  `k S_x(N) + c N^(1/d) ≤ (k-1) N`.
* `window_deficit_needs_k`: the guard (`k = p = 0` is false at `√2`).

Weight.  A quantitative necessary condition on any eventual `1^k`-avoider (or window-capped
stream) among algebraic irrationals, from the classical digit-sum bound.  It does not prove
that `11` (or `1^k`) recurs in any specific number.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowDeficit

open NormalNumbers TriplePin TwoFrequency WindowedBlock EightBridge OnesTransfer QuadraticOnes
  PolyCarry PolyOnes BBCPProof Polynomial
open NormalNumbers.SqrtTwoRoutes.PairSqrtCount (wt wt_bit wt_add wt_zero)
open NormalNumbers.SqrtTwoRoutes.QuadraticPair (wt_le_self wt_mod_le onesCount_eq_wt
  onesCount_add_int)
open NormalNumbers.SqrtTwoRoutes.MenuCount (code code_nonneg code_lt)
open scoped Classical

/-! ## Weight of a split -/

/-- If `2^N Z = A + τ` with `0 ≤ τ ≤ p`, the first `N` digits of `Z` hold at most `wt A + p`
ones. -/
theorem ones_of_split {Z τ : ℝ} {A p N : ℕ} (hτ0 : 0 ≤ τ) (hτp : τ ≤ p)
    (hs : (2 : ℝ) ^ N * Z = A + τ) : onesCount Z N ≤ wt A + p := by
  rw [onesCount_eq_wt]
  have hZ0 : 0 ≤ Z := by
    have h : (0 : ℝ) ≤ 2 ^ N * Z := by
      rw [hs]; have := Nat.cast_nonneg (α := ℝ) A; linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ N)).1 h
  set e := ⌊τ⌋₊
  have he : e ≤ p := by
    have := Nat.floor_le_floor hτp
    rwa [Nat.floor_natCast] at this
  set q := ⌊Z⌋
  have hq0 : 0 ≤ q := Int.floor_nonneg.2 hZ0
  have hcode : code N Z = ((A + e : ℕ) : ℤ) - 2 ^ N * q := by
    unfold MenuCount.code
    have e2 : (2 : ℝ) ^ N * Int.fract Z = τ + (((A : ℤ) - 2 ^ N * q : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast
      linear_combination hs
    rw [e2, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor hτ0]
    push_cast; ring
  have hc0 := code_nonneg N Z
  have hc1 := code_lt N Z
  have hmod : (code N Z).toNat = (A + e) % 2 ^ N := by
    set c := (code N Z).toNat
    have hcz : (c : ℤ) = code N Z := Int.toNat_of_nonneg hc0
    have hclt : c < 2 ^ N := by
      have : (c : ℤ) < 2 ^ N := by rw [hcz]; exact hc1
      exact_mod_cast this
    have hsum : A + e = c + 2 ^ N * q.toNat := by
      have : ((A + e : ℕ) : ℤ) = (c : ℤ) + 2 ^ N * (q.toNat : ℤ) := by
        rw [hcz, hcode, Int.toNat_of_nonneg hq0]; ring
      exact_mod_cast this
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hclt]
  rw [hmod]
  calc wt ((A + e) % 2 ^ N) ≤ wt (A + e) := wt_mod_le _ _
    _ ≤ wt A + wt e := wt_add _ _
    _ ≤ wt A + e := Nat.add_le_add_left (wt_le_self e) _
    _ ≤ wt A + p := by omega

/-- The accumulated deficits `Acc N = Σ_{n<N} d n 2^(N-1-n)`. -/
def Acc (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => 2 * Acc d N + d N

lemma wt_acc_le (d : ℕ → ℕ) (N : ℕ) : wt (Acc d N) ≤ ∑ n ∈ Finset.range N, d n := by
  induction N with
  | zero => simp [Acc, wt_zero]
  | succ N ih =>
    rw [Acc, Finset.sum_range_succ]
    have h1 : wt (2 * Acc d N) = wt (Acc d N) := by
      have := wt_bit (Acc d N) 0 (by norm_num); simpa using this
    calc wt (2 * Acc d N + d N) ≤ wt (2 * Acc d N) + wt (d N) := wt_add _ _
      _ ≤ wt (Acc d N) + d N := by rw [h1]; exact Nat.add_le_add_left (wt_le_self _) _
      _ ≤ _ := by omega

lemma two_pow_T {T : ℕ → ℝ} {d : ℕ → ℕ} (hrec : ∀ n, 2 * T n = d n + T (n + 1)) (N : ℕ) :
    (2 : ℝ) ^ N * T 0 = Acc d N + T N := by
  induction N with
  | zero => simp [Acc]
  | succ N ih =>
    rw [pow_succ, Acc]; push_cast
    have := hrec N
    linear_combination 2 * ih + this

lemma T_nonneg_of {T : ℕ → ℝ} {d : ℕ → ℕ} (hrec : ∀ n, 2 * T n = d n + T (n + 1)) {K : ℝ}
    (hK : ∀ n, -K ≤ T n) (n : ℕ) : 0 ≤ T n := by
  have hit : ∀ J, T (n + J) ≤ 2 ^ J * T n := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have h := hrec (n + J)
      have hd : (0 : ℝ) ≤ d (n + J) := Nat.cast_nonneg _
      rw [show n + (J + 1) = n + J + 1 by omega, pow_succ]
      nlinarith
  by_contra hc
  push Not at hc
  have hK0 : 0 ≤ K := by have := hK n; linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (K / (-T n)) (by norm_num : (1 : ℝ) < 2)
  have h1 := hit J
  have h2 := hK (n + J)
  have hTn : 0 < -T n := by linarith
  have : K < 2 ^ J * (-T n) := by rwa [div_lt_iff₀ hTn] at hJ
  linarith

/-! ## Sliding windows -/

lemma onesCount_eq_sum (y : ℝ) (N : ℕ) : onesCount y N = ∑ m ∈ Finset.range N, dg y m := by
  unfold onesCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl; intro m _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (dg_le y m) with h | h <;> simp [h]

lemma shift_le (a : ℕ → ℕ) (ha : ∀ m, a m ≤ 1) (N r : ℕ) :
    ∑ m ∈ Finset.range N, a m ≤ ∑ n ∈ Finset.range N, a (n + r) + r := by
  have h1 : ∑ m ∈ Finset.range N, a m ≤ ∑ m ∈ Finset.range (r + N), a m :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_add] at h1
  have h2 : ∑ m ∈ Finset.range r, a m ≤ r := by
    calc _ ≤ ∑ m ∈ Finset.range r, 1 := Finset.sum_le_sum fun m _ => ha m
      _ = r := by simp
  have h3 : ∑ n ∈ Finset.range N, a (r + n) = ∑ n ∈ Finset.range N, a (n + r) :=
    Finset.sum_congr rfl fun n _ => by rw [add_comm]
  omega

lemma window_sum_ge (a : ℕ → ℕ) (ha : ∀ m, a m ≤ 1) (k N : ℕ) :
    k * ∑ m ∈ Finset.range N, a m ≤
      ∑ n ∈ Finset.range N, ∑ r ∈ Finset.range k, a (n + r) + k * k := by
  rw [Finset.sum_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := shift_le a ha N k
    have e1 : (k + 1) * ∑ m ∈ Finset.range N, a m = k * ∑ m ∈ Finset.range N, a m +
        ∑ m ∈ Finset.range N, a m := by ring
    have e2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega

/-! ## The deficit -/

/-- **A one-sided window cap forces a density deficit.**  `x` irrational, a root of a nonzero
rational polynomial of degree `≤ d`; every window of `k` digits from position `M` on holds at
most `p` ones.  Then `k S_x(N) + c N^(1/d) ≤ p N` for all large `N`. -/
theorem window_deficit {x : ℝ} (hx : Irrational x) {d : ℕ} {P : ℚ[X]} (hP : P ≠ 0)
    (hPd : P.natDegree ≤ d) (hPx : aeval x P = 0) {k p M : ℕ} (hk : 1 ≤ k)
    (hcap : ∀ n ≥ M, ∑ r ∈ Finset.range k, dg x (n + r) ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (k : ℝ) * onesCount x N + c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ p * N := by
  -- the windows
  set W : ℕ → ℕ := fun n => ∑ r ∈ Finset.range k, dg x (M + n + r)
  have hW : ∀ n, W n ≤ p := fun n => hcap (M + n) (by omega)
  set dd : ℕ → ℕ := fun n => p - W n
  set T : ℕ → ℝ := fun n => p - ∑ r ∈ Finset.range k, orb x (M + n + r)
  have hrec : ∀ n, 2 * T n = dd n + T (n + 1) := by
    intro n
    simp only [T, dd]
    rw [Nat.cast_sub (hW n)]
    simp only [W]; push_cast
    have : ∀ r ∈ Finset.range k, 2 * orb x (M + n + r) =
        (dg x (M + n + r) : ℝ) + orb x (M + (n + 1) + r) := fun r _ => by
      rw [theta_succ, show M + n + r + 1 = M + (n + 1) + r by omega]
    have hs := Finset.sum_congr rfl this
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    linarith
  have hTp : ∀ n, T n ≤ p := fun n => by
    simp only [T]
    have := Finset.sum_nonneg fun r (_ : r ∈ Finset.range k) => orb_nonneg x (M + n + r)
    linarith
  have hTk : ∀ n, -(k : ℝ) ≤ T n := fun n => by
    simp only [T]
    have : ∑ r ∈ Finset.range k, orb x (M + n + r) ≤ ∑ r ∈ Finset.range k, (1 : ℝ) :=
      Finset.sum_le_sum fun r _ => (orb_lt_one x _).le
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith
  have hT0 : ∀ n, 0 ≤ T n := T_nonneg_of hrec hTk
  -- the upper bound on ones of `T 0`
  have hup : ∀ N, onesCount (T 0) N ≤ ∑ n ∈ Finset.range N, dd n + p := fun N =>
    (ones_of_split (hT0 N) (hTp N) (two_pow_T hrec N)).trans
      (Nat.add_le_add_right (wt_acc_le dd N) _)
  -- `T 0 = integer - H x`
  set H : ℕ := (2 ^ k - 1) * 2 ^ M
  have hH : 0 < H := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 0 < 2 ^ k - 1 := by omega
    positivity
  have hgeo : ∀ n : ℕ, ∑ r ∈ Finset.range n, (2 : ℝ) ^ r = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hT0def : T 0 = p - ∑ r ∈ Finset.range k, orb x (M + r) := by simp only [T, add_zero]
  have hTint : T 0 = -((H : ℝ) * x) +
      ((p + ∑ r ∈ Finset.range k, ⌊(2 : ℝ) ^ (M + r) * x⌋ : ℤ) : ℝ) := by
    rw [hT0def]
    have h1 : ∀ r ∈ Finset.range k,
        orb x (M + r) = (2 : ℝ) ^ (M + r) * x - ⌊(2 : ℝ) ^ (M + r) * x⌋ := fun r _ => by
      have := pow_mul_eq x (M + r); linarith
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have h2 : ∑ r ∈ Finset.range k, (2 : ℝ) ^ (M + r) * x = (H : ℝ) * x := by
      rw [← Finset.sum_mul]; congr 1
      simp only [H]
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; push_cast
      rw [← hgeo k, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; rw [pow_add]; ring
    rw [h2]; push_cast; ring
  have hones_eq : ∀ N, onesCount (T 0) N = onesCount (-((H : ℝ) * x)) N := fun N => by
    rw [hTint, onesCount_add_int]
  -- the lower bound, from `bbcpOnes` at `fract (H (-x))`
  obtain ⟨-, hD2, hDd, -, -⟩ := minpoly_data hx hP hPd hPx
  have hd2 : 2 ≤ d := hD2.trans hDd
  have hnx : Irrational (-x) := hx.neg
  have hPn0 : P.comp (-X) ≠ 0 := by
    intro h0
    apply hP
    have : (P.comp (-X)).comp (-X) = P := by
      rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
    rw [← this, h0, zero_comp]
  have hPnd : (P.comp (-X)).natDegree ≤ d := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]; exact hPd
  have hPnx : aeval (-x) (P.comp (-X)) = 0 := by
    rw [aeval_comp, map_neg, aeval_X, neg_neg, hPx]
  obtain ⟨q, hq, hqd, hqx⟩ := poly_fract H hH hPn0 hPnd hPnx
  have hz : Irrational ((H : ℝ) * -x) := hnx.natCast_mul hH.ne'
  have hξ : Irrational (Int.fract ((H : ℝ) * -x)) := by rw [Int.fract]; exact hz.sub_intCast _
  have hξ0 : 0 < Int.fract ((H : ℝ) * -x) := by
    rcases (Int.fract_nonneg ((H : ℝ) * -x)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hξ; exact ⟨0, by rw [← h]; simp⟩
  obtain ⟨c, hc, N₀, Hlow⟩ := bbcpOnes _ hξ0 (Int.fract_lt_one _) hξ d q hq hqd hqx
  -- the counting, in `ℕ`
  set a : ℕ → ℕ := fun m => dg x (M + m)
  have ha : ∀ m, a m ≤ 1 := fun m => dg_le x _
  have hWa : ∀ n, W n = ∑ r ∈ Finset.range k, a (n + r) := fun n =>
    Finset.sum_congr rfl fun r _ => by simp only [a, add_assoc]
  set C : ℕ := p + k * k + k * M
  have hcount : ∀ N, onesCount (T 0) N + k * onesCount x N ≤ p * N + C := by
    intro N
    have h1 := hup N
    have h2 : ∑ n ∈ Finset.range N, dd n + ∑ n ∈ Finset.range N, W n = p * N := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun n _ => Nat.sub_add_cancel (hW n)]
      simp [mul_comm]
    have h3 : k * ∑ m ∈ Finset.range N, a m ≤ ∑ n ∈ Finset.range N, W n + k * k := by
      rw [Finset.sum_congr rfl fun n _ => hWa n]; exact window_sum_ge a ha k N
    have h4 : onesCount x N ≤ ∑ m ∈ Finset.range N, a m + M := by
      rw [onesCount_eq_sum]
      have e1 : ∑ m ∈ Finset.range N, dg x m ≤ ∑ m ∈ Finset.range (M + N), dg x m :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_add] at e1
      have e2 : ∑ m ∈ Finset.range M, dg x m ≤ M := by
        calc _ ≤ ∑ m ∈ Finset.range M, 1 := Finset.sum_le_sum fun m _ => dg_le x m
          _ = M := by simp
      have e3 : ∑ n ∈ Finset.range N, dg x (M + n) = ∑ m ∈ Finset.range N, a m := rfl
      omega
    have h5 : k * onesCount x N ≤ k * ∑ m ∈ Finset.range N, a m + k * M := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ h4
    simp only [C]
    omega
  -- assemble
  have hd0 : d ≠ 0 := by omega
  refine ⟨c / 2, by positivity, max N₀ ⌈(2 * C / c) ^ d⌉₊, fun N hN => ?_⟩
  have hl := Hlow N (le_of_max_le_left hN)
  rw [onesCount_fract, show (H : ℝ) * -x = -((H : ℝ) * x) by ring, ← hones_eq] at hl
  have hcR : ((onesCount (T 0) N : ℕ) : ℝ) + k * (onesCount x N : ℝ) ≤ p * N + C := by
    exact_mod_cast hcount N
  have hbig : 2 * C / c ≤ (N : ℝ) ^ ((1 : ℝ) / d) := by
    have hN' : (2 * C / c) ^ d ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_right hN)
    have hm := Real.rpow_le_rpow (by positivity) hN' (by positivity : (0 : ℝ) ≤ 1 / d)
    rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) hd0, ← one_div] at hm
  have hC : (C : ℝ) ≤ c / 2 * (N : ℝ) ^ ((1 : ℝ) / d) := by
    have := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ c / 2)
    have e : c / 2 * (2 * C / c) = C := by field_simp
    linarith
  linarith

/-- **Eventual absence of `1^k`** (`k ≥ 1`) in an algebraic irrational of degree `≤ d` forces
`k S_x(N) + c N^(1/d) ≤ (k - 1) N` for all large `N`. -/
theorem no_run_deficit {x : ℝ} (hx : Irrational x) {d : ℕ} {P : ℚ[X]} (hP : P ≠ 0)
    (hPd : P.natDegree ≤ d) (hPx : aeval x P = 0) {k M : ℕ} (hk : 1 ≤ k)
    (hno : ∀ n ≥ M, ∃ r < k, dg x (n + r) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (k : ℝ) * onesCount x N + c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ ((k - 1 : ℕ) : ℝ) * N := by
  refine window_deficit hx hP hPd hPx hk (M := M) fun n (hn : n ≥ M) => ?_
  obtain ⟨r, hr, h0⟩ := hno n hn
  have hsplit := Finset.sum_erase_add (Finset.range k) (fun j => dg x (n + j))
    (Finset.mem_range.2 hr)
  have hle : ∑ j ∈ (Finset.range k).erase r, dg x (n + j) ≤ k - 1 := by
    calc _ ≤ ∑ j ∈ (Finset.range k).erase r, 1 := Finset.sum_le_sum fun j _ => dg_le x _
      _ = k - 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hr),
          Finset.card_range, smul_eq_mul, mul_one]
  simp only [h0, add_zero] at hsplit
  omega

/-- **Guard check**: the hypothesis `1 ≤ k` is needed.  At `k = p = 0` the cap is vacuous and the
conclusion `c N^(1/2) ≤ 0` fails for `x = √2`. -/
theorem window_deficit_needs_k :
    ¬ ∀ {x : ℝ}, Irrational x → ∀ {d : ℕ} {P : ℚ[X]}, P ≠ 0 → P.natDegree ≤ d →
      aeval x P = 0 → ∀ {k p M : ℕ}, (∀ n ≥ M, ∑ r ∈ Finset.range k, dg x (n + r) ≤ p) →
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
          (k : ℝ) * onesCount x N + c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ p * N := by
  intro H
  have hP : (X ^ 2 - C 2 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have hPd : (X ^ 2 - C 2 : ℚ[X]).natDegree ≤ 2 := by rw [natDegree_X_pow_sub_C]
  have hPx : aeval (Real.sqrt 2) (X ^ 2 - C 2 : ℚ[X]) = 0 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨c, hc, N₀, h⟩ := H irrational_sqrt_two hP hPd hPx (k := 0) (p := 0) (M := 0)
    (fun n _ => by simp)
  have := h (N₀ + 1) (by omega)
  simp only [Nat.cast_zero, zero_mul, zero_add] at this
  have : 0 < c * ((N₀ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) := by positivity
  linarith

/-! ## The open premise for recurrence -/

/-- **The missing estimate** (open): the ones of `x` come within `c N^(1/d)` of the `1^k`-free
ceiling `(k-1) N / k` at arbitrarily large `N`, for every `c > 0`. -/
def OnesNearCeiling (x : ℝ) (k d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, ∃ N ≥ N₀,
    ((k - 1 : ℕ) : ℝ) * N < (k : ℝ) * onesCount x N + c * (N : ℝ) ^ ((1 : ℝ) / d)

/-- **Transfer**: under `OnesNearCeiling`, `1^k` recurs in every algebraic irrational `x` of
degree `≤ d` (at arbitrarily late positions). -/
theorem run_of_onesNearCeiling {x : ℝ} (hx : Irrational x) {d : ℕ} {P : ℚ[X]} (hP : P ≠ 0)
    (hPd : P.natDegree ≤ d) (hPx : aeval x P = 0) {k : ℕ} (hk : 1 ≤ k)
    (hnear : OnesNearCeiling x k d) (M : ℕ) : ∃ n ≥ M, ∀ r < k, dg x (n + r) = 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc0, N₀, H⟩ := no_run_deficit hx hP hPd hPx hk (M := M) fun n hn => by
    obtain ⟨r, hr, h⟩ := hc n hn
    exact ⟨r, hr, by have := dg_le x (n + r); omega⟩
  obtain ⟨N, hN, hlt⟩ := hnear c hc0 N₀
  linarith [H N hN]

end NormalNumbers.SqrtTwoRoutes.WindowDeficit
