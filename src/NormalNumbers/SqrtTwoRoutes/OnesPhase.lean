/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenPhase

/-!
# All 32 five-bit words from the proper-moment premise plus the ones count of `3 z`

`z` is any real, the target
stream is `3 z`, `T`, `P`, `F` as in `SevenPhase`, `D = lagc_7`, and `X N` = ones of `3 z` among
digits `n < N`.

* `h r = ((3 u r) % 512) / 256` with `u r = 4 r + r / 32` (the nine bits `r` then the first two
  bits of `r`).  `h_cert` (kernel): the same value for every carry `c < 3`; `h_sum`: `Σ h = 64`;
  `h_top`: `Σ h(r) s_r = -2`.  So where `z` reads `r` at `n` with lag-7 agreement at `n` and
  `n + 1`, the first digit of `3 z` at `n` is `h r` (`digit_good`).
* `ones_close`: `|X - H| ≤ 2 D + 1`, `H = Σ_r h(r) occ_r`.
* `H_walsh`: `|128 H - 64 N + 2 T| ≤ 64 P` (each `|Pen_r| ≤ P`, `pen_eq`).
* **`obstruction`**: for a direct code `b` of `W` with parity sign `s`,
  `|128 X - (64 + 2 s) N| ≤ 33024 F_W + 322 P + 640`; `obstruction14` / `obstruction17`:
  `2 |64 X - 31 N| ≤ 33024 F_14 + 322 P + 640` and the same with `33`, `F_17`.
  So if `01110` stops occurring, `X / N → 31/64` along every sequence with `P = o(N)`; for
  `10001` the limit is `33/64`.  Any other accumulation point of `X / N` on such a sequence
  makes all 32 recur.
* **`all32_ineq`**: for EVERY `W < 32`,
  `2 N ≤ 33024 F_W + 322 P + 64 |2 X - N| + 640`, with the direct code `SevenPhase.bC W`.
  The two pure seven-periodic parity phases have ones frequency `31/64` and `33/64` in `3 z`,
  which is why one ordinary bit count separates them from `1/2`.

Application (`z = √2 / 3`, `3 z = √2`): under the OPEN joint premise `OnesAndMoments`
(at arbitrarily large `N`, `900 P N ≤ N` AND the ones of `√2` among the first `N` digits within
`N / 100` of `N / 2`), `all32_freq` and `all32_recur`: every five-bit word has linear count
along that sequence and recurs in `√2`.  Both premises are open; no lag or `√N` input is used.
-/

namespace NormalNumbers.SqrtTwoRoutes.OnesPhase

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase MenuCoverWord

/-! ## The carry-free leading bit -/

def u9 (r : ℕ) : ℕ := 4 * r + r / 32

def h (r : ℕ) : ℕ := ((3 * u9 r) % 512) / 256

theorem h_cert : ∀ r < 128, ∀ c < 3, ((3 * u9 r + c) % 512) / 256 = h r := by decide +kernel

theorem h_sum : ∑ r ∈ Finset.range 128, (h r : ℤ) = 64 := by decide +kernel

theorem h_top : ∑ r ∈ Finset.range 128, (h r : ℤ) * sgnv r = -2 := by decide +kernel

theorem h_le (r : ℕ) : h r ≤ 1 := by
  unfold h; have := Nat.mod_lt (3 * u9 r) (show 0 < 512 by norm_num); omega

theorem direct_all : ∀ W < 32, bC W < 128 ∧ sends (bC W) 7 W := by decide +kernel

/-- Nine digits: `r` then its first two bits. -/
def w9 (r i : ℕ) : ℕ := wv r (i % 7)

theorem val9 (r : ℕ) (hr : r < 128) : ∑ k ∈ Finset.range 9, 2 ^ (9 - 1 - k) * w9 r k = u9 r := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, w9, wv, u9]; norm_num; omega

/-! ## Windows of `z` -/

variable (z : ℝ)

/-- The seven-bit window value of `z` at `n`. -/
noncomputable def win (n : ℕ) : ℕ := ∑ k ∈ Finset.range 7, 2 ^ (7 - 1 - k) * dg z (n + k)

theorem win_lt (n : ℕ) : win z n < 128 := by
  have := fun k => dg_le z (n + k)
  simp only [win, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  have h4 := this 4; have h5 := this 5; have h6 := this 6
  norm_num at *; omega

theorem reads_iff (n r : ℕ) (hr : r < 128) :
    (∀ i < 7, dg z (n + i) = wv r i) ↔ win z n = r := by
  have hd := fun k => dg_le z (n + k)
  constructor
  · intro hrd
    unfold win
    rw [← val7 r hr]
    exact Finset.sum_congr rfl fun k hk => by rw [hrd k (Finset.mem_range.mp hk)]
  · intro he i hi
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have h4 := hd 4; have h5 := hd 5; have h6 := hd 6
    simp only [win, Finset.sum_range_succ, Finset.sum_range_zero] at he
    norm_num at he
    subst he
    unfold wv
    interval_cases i <;> simp only [add_zero] at * <;> norm_num <;> omega

/-- `occ_r` is the fiber count of `win`. -/
theorem occ_eq (r N : ℕ) (hr : r < 128) :
    occW (dg z) 7 (wv r) N = ((Finset.range N).filter fun n => win z n = r).card := by
  unfold occW
  congr 1
  exact Finset.filter_congr fun n _ => reads_iff z n r hr

/-- `H N = Σ_r h(r) occ_r N`. -/
noncomputable def H (N : ℕ) : ℤ := ∑ r ∈ Finset.range 128, (h r : ℤ) * occW (dg z) 7 (wv r) N

theorem H_eq (N : ℕ) : H z N = ∑ n ∈ Finset.range N, (h (win z n) : ℤ) := by
  unfold H
  have hr : ∀ r ∈ Finset.range 128, (h r : ℤ) * occW (dg z) 7 (wv r) N =
      ∑ n ∈ Finset.range N, if win z n = r then (h r : ℤ) else 0 := by
    intro r hr
    rw [occ_eq z r N (Finset.mem_range.mp hr), Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_ite_eq]
  simp [win_lt z n]

/-- Ones of `3 z` among digits `n < N`. -/
noncomputable def X (N : ℕ) : ℕ := ((Finset.range N).filter fun n => dg (3 * z) n = 1).card

/-! ## The leading digit of `3 z` at a good start -/

theorem code_one (y : ℝ) (n : ℕ) : (dg y n : ℤ) = code 5 ((2 : ℝ) ^ n * y) / 16 := by
  have ho := (occursAt_iff_code y [dg y n]
    (by intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact dg_lt y n) n).mp
    (fun i hi => by
    simp at hi; subst hi; simp; rfl)
  simp only [List.length_singleton, blockNatVal, List.foldl_cons, List.foldl_nil, zero_mul,
    zero_add] at ho
  unfold MenuCount.code at ho ⊢
  set f := Int.fract ((2 : ℝ) ^ n * y)
  rw [Int.floor_eq_iff] at ho
  have e1 : ⌊(2 : ℝ) ^ 5 * f⌋ / 16 = ⌊(2 : ℝ) ^ 1 * f⌋ := by
    have hV1 := Int.floor_le ((2 : ℝ) ^ 5 * f)
    have hV2 := Int.lt_floor_add_one ((2 : ℝ) ^ 5 * f)
    set V := ⌊(2 : ℝ) ^ 5 * f⌋
    have q1 := Int.ediv_mul_le V (show (16 : ℤ) ≠ 0 by norm_num)
    have q2 := Int.lt_ediv_add_one_mul_self V (show (0 : ℤ) < 16 by norm_num)
    have q3 : V + 1 ≤ (V / 16 + 1) * 16 := by omega
    have r1 : ((V / 16 : ℤ) : ℝ) * 16 ≤ V := by exact_mod_cast q1
    have r3 : (V : ℝ) + 1 ≤ ((V / 16 : ℤ) + 1 : ℝ) * 16 := by exact_mod_cast q3
    rw [eq_comm, Int.floor_eq_iff]
    rw [show (2 : ℝ) ^ 5 = 32 by norm_num] at hV1 hV2
    rw [show (2 : ℝ) ^ 1 = 2 by norm_num]
    constructor <;> linarith
  rw [e1, eq_comm, Int.floor_eq_iff]
  exact ho

/-- **At a good start the first digit of `3 z` is `h (win n)`.** -/
theorem digit_good {n : ℕ} (h0 : dg z n = dg z (n + 7)) (h1 : dg z (n + 1) = dg z (n + 1 + 7)) :
    dg (3 * z) n = h (win z n) := by
  set r := win z n
  have hr := win_lt z n
  have hread := (reads_iff z n r hr).mpr rfl
  have h9 : ∀ i < 9, dg z (n + i) = w9 r i := by
    intro i hi
    unfold w9
    rcases Nat.lt_or_ge i 7 with h7 | h7
    · rw [Nat.mod_eq_of_lt h7]; exact hread i h7
    · interval_cases i
      · rw [show n + 7 = n + 0 + 7 by ring, ← h0]; simpa using hread 0 (by norm_num)
      · rw [show n + 8 = n + 1 + 7 by ring, ← h1]; exact hread 1 (by norm_num)
  obtain ⟨c, hc, hcode⟩ := code_three z n (a := 9) (by norm_num) (window_of_digits z h9 (val9 r hr))
  have := code_one (3 * z) n
  rw [hcode] at this
  have e : (((3 * u9 r + c) % 2 ^ 9) / 2 ^ (9 - 5) : ℕ) / 16 = h r := by
    rw [← h_cert r hr c hc]; norm_num; omega
  have : (dg (3 * z) n : ℤ) = (h r : ℤ) := by
    rw [this]; exact_mod_cast e
  exact_mod_cast this

/-! ## The ones count against `H` -/

theorem ones_close (N : ℕ) : |(X z N : ℤ) - H z N| ≤ 2 * lagc (dg z) 7 N + 1 := by
  classical
  have hX : (X z N : ℤ) = ∑ n ∈ Finset.range N, (dg (3 * z) n : ℤ) := by
    unfold X
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (dg_le (3 * z) n) with e | e <;> simp [e]
  rw [hX, H_eq, ← Finset.sum_sub_distrib]
  set bad := (Finset.range N).filter fun n => dg z n ≠ dg z (n + 7) ∨
    dg z (n + 1) ≠ dg z (n + 1 + 7)
  have hterm : ∀ n ∈ Finset.range N, |(dg (3 * z) n : ℤ) - h (win z n)| ≤
      if n ∈ bad then 1 else 0 := by
    intro n hn
    by_cases hb : n ∈ bad
    · rw [if_pos hb]
      have a1 := dg_le (3 * z) n; have a2 := h_le (win z n)
      rw [abs_le]; constructor <;> omega
    · rw [if_neg hb]
      simp only [bad, Finset.mem_filter, not_and, not_or, not_not] at hb
      obtain ⟨e0, e1⟩ := hb hn
      rw [digit_good z e0 e1]; simp
  have hb1 : (bad.card : ℤ) ≤ 2 * lagc (dg z) 7 N + 1 := by
    have hsub : bad ⊆ ((Finset.range N).filter fun n => dg z n ≠ dg z (n + 7)) ∪
        (((Finset.range N).filter fun n => dg z (n + 1) ≠ dg z (n + 1 + 7))) := by
      intro n hn
      simp only [bad, Finset.mem_filter] at hn
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hn.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    have hB : ((Finset.range N).filter fun n => dg z (n + 1) ≠ dg z (n + 1 + 7)).card ≤
        lagc (dg z) 7 (N + 1) := by
      unfold lagc
      have : ((Finset.range N).filter fun n => dg z (n + 1) ≠ dg z (n + 1 + 7)).map
          ⟨(· + 1), add_left_injective 1⟩ ⊆
          (Finset.range (N + 1)).filter fun n => dg z n ≠ dg z (n + 7) := by
        intro m hm
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
          Finset.mem_range] at hm
        obtain ⟨n, ⟨hn, hne⟩, rfl⟩ := hm
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hne⟩
      simpa using Finset.card_le_card this
    have hA : ((Finset.range N).filter fun n => dg z n ≠ dg z (n + 7)).card =
        lagc (dg z) 7 N := by unfold lagc; congr 1
    have hl := lagc_add_le z N 1
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have : bad.card ≤ 2 * lagc (dg z) 7 N + 1 := by omega
    exact_mod_cast this
  calc |∑ n ∈ Finset.range N, ((dg (3 * z) n : ℤ) - h (win z n))|
      ≤ ∑ n ∈ Finset.range N, |(dg (3 * z) n : ℤ) - h (win z n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, (if n ∈ bad then (1 : ℤ) else 0) := Finset.sum_le_sum hterm
    _ = bad.card := by
        rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext n; simp only [bad, Finset.mem_filter]; tauto
    _ ≤ _ := hb1

/-! ## `H` by Walsh moments -/

theorem pen_abs (v N : ℕ) : |Pen (dg z) 7 (wv v) N| ≤ P z N := by
  unfold Pen P
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  rcases prod_pm t (wv v) (wv_lt v) with e | e <;> rw [e] <;> simp

theorem H_walsh (N : ℕ) : |128 * H z N - 64 * N + 2 * T z N| ≤ 64 * P z N := by
  have hocc : ∀ r ∈ Finset.range 128, 128 * (occW (dg z) 7 (wv r) N : ℤ) =
      N + sgnv r * T z N - Pen (dg z) 7 (wv r) N := by
    intro r _
    have := pen_eq (dg z) (dg_lt z) (k := 7) (by norm_num) (wv r) (wv_lt r) N
    unfold sgnv T; norm_num at this; linarith
  have e : 128 * H z N - 64 * N + 2 * T z N =
      -∑ r ∈ Finset.range 128, (h r : ℤ) * Pen (dg z) 7 (wv r) N := by
    unfold H
    rw [Finset.mul_sum]
    have : ∑ r ∈ Finset.range 128, 128 * ((h r : ℤ) * occW (dg z) 7 (wv r) N) =
        ∑ r ∈ Finset.range 128, ((h r : ℤ) * N + (h r : ℤ) * sgnv r * T z N -
          (h r : ℤ) * Pen (dg z) 7 (wv r) N) :=
      Finset.sum_congr rfl fun r hr => by rw [mul_left_comm, hocc r hr]; ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, h_sum, h_top]
    ring
  rw [e, abs_neg]
  calc _ ≤ ∑ r ∈ Finset.range 128, |(h r : ℤ) * Pen (dg z) 7 (wv r) N| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range 128, (h r : ℤ) * P z N := Finset.sum_le_sum fun r _ => by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pen_abs z r N) (Int.natCast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, h_sum]

/-! ## Every five-bit word -/

/-- **The frequency obstruction** for one direct code `b` of `W` with parity sign `s`:
`|128 X - (64 + 2 s) N| ≤ 33024 F_W + 322 P + 640`.  So if `W` stops occurring, `X / N` must
approach `(32 + s) / 64` along every sequence with `P = o(N)`. -/
theorem obstruction {b W : ℕ} (hb : b < 128) (hs : sends b 7 W) (N : ℕ) :
    |128 * (X z N : ℤ) - (64 + 2 * sgnv b) * N| ≤ 33024 * F z W N + 322 * P z N + 640 := by
  have i1 := walsh_lower z b N
  have hFb : (occW (dg z) 7 (wv b) N : ℤ) ≤ F z W N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 b hb) hs N
  have hl := lag_le z (sgnv b) (sgnv_pm b) N
  have hc := abs_le.mp (ones_close z N)
  have hw := abs_le.mp (H_walsh z N)
  have hP0 : 0 ≤ P z N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD0 : (0 : ℤ) ≤ lagc (dg z) 7 N := by positivity
  rw [abs_le]
  rcases sgnv_pm b with e | e <;> rw [e] at i1 hl ⊢ <;> constructor <;>
    nlinarith [hc.1, hc.2, hw.1, hw.2]

/-- `01110`: if it stops occurring, `X / N → 31 / 64` wherever `P = o(N)`. -/
theorem obstruction14 (N : ℕ) :
    2 * |64 * (X z N : ℤ) - 31 * N| ≤ 33024 * F z 14 N + 322 * P z N + 640 := by
  have := obstruction z (b := 19) (by norm_num) cert_pair.1 N
  have e : sgnv 19 = -1 := by decide +kernel
  rw [e] at this
  rw [show 2 * |64 * (X z N : ℤ) - 31 * N| = |128 * (X z N : ℤ) - (64 + 2 * -1) * N| by
    rw [← abs_two, ← abs_mul, abs_two]; ring_nf]
  exact this

/-- `10001`: if it stops occurring, `X / N → 33 / 64` wherever `P = o(N)`. -/
theorem obstruction17 (N : ℕ) :
    2 * |64 * (X z N : ℤ) - 33 * N| ≤ 33024 * F z 17 N + 322 * P z N + 640 := by
  have := obstruction z (b := 23) (by norm_num) cert_pair.2.1 N
  have e : sgnv 23 = 1 := by decide +kernel
  rw [e] at this
  rw [show 2 * |64 * (X z N : ℤ) - 33 * N| = |128 * (X z N : ℤ) - (64 + 2 * 1) * N| by
    rw [← abs_two, ← abs_mul, abs_two]; ring_nf]
  exact this

/-- **All 32 words**: `2 N ≤ 33024 F_W + 322 P + 64 |2 X - N| + 640` for every `N`. -/
theorem all32_ineq {W : ℕ} (hW : W < 32) (N : ℕ) :
    2 * (N : ℤ) ≤ 33024 * F z W N + 322 * P z N + 64 * |2 * (X z N : ℤ) - N| + 640 := by
  obtain ⟨hb, hs⟩ := direct_all W hW
  set b := bC W
  have i1 := walsh_lower z b N
  have hFb : (occW (dg z) 7 (wv b) N : ℤ) ≤ F z W N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 b hb) hs N
  have hl := lag_le z (sgnv b) (sgnv_pm b) N
  have hc := ones_close z N
  have hw := H_walsh z N
  have hT : -(sgnv b * T z N) ≤ |T z N| := by
    rcases sgnv_pm b with e | e <;> rw [e]
    · simpa using neg_le_abs (T z N)
    · simpa using le_abs_self (T z N)
  have hT2 : 2 * |T z N| ≤
      64 * |2 * (X z N : ℤ) - N| + 64 * P z N + 256 * lagc (dg z) 7 N + 128 := by
    have a1 := abs_le.mp hc
    have a2 := abs_le.mp hw
    rcases abs_cases (T z N) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (2 * (X z N : ℤ) - N) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;>
      linarith [a1.1, a1.2, a2.1, a2.2]
  linarith

/-! ## `√2` under the joint premise -/

/-- At `z = √2 / 3`, `X` is the ordinary ones count of `√2`. -/
theorem X_sqrt_two (N : ℕ) :
    X SqrtThirdLag.z N = ((Finset.range N).filter fun n => dg (Real.sqrt 2) n = 1).card := by
  unfold X; rw [three_z]

/-- **OPEN joint premise**: at arbitrarily large `N`, the proper seven-bit Walsh mass of `√2 / 3`
is at most `N / 900` AND the ones of `√2` among its first `N` digits are within `N / 100` of
`N / 2`. -/
def OnesAndMoments : Prop :=
  ∀ L : ℕ, ∃ N ≥ L, 900 * P SqrtThirdLag.z N ≤ N ∧
    100 * |2 * (X SqrtThirdLag.z N : ℤ) - N| ≤ 2 * N

/-- Linear counts of every five-bit word of `√2` along the premise's sequence. -/
theorem all32_freq (hp : OnesAndMoments) {W : ℕ} (hW : W < 32) (L : ℕ) :
    ∃ N ≥ L, (N : ℤ) ≤ 92000 * F SqrtThirdLag.z W N + 2200 := by
  obtain ⟨N, hN, h1, h2⟩ := hp L
  refine ⟨N, hN, ?_⟩
  have := all32_ineq SqrtThirdLag.z hW N
  have hP0 : 0 ≤ P SqrtThirdLag.z N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF0 : (0 : ℤ) ≤ F SqrtThirdLag.z W N := by positivity
  linarith

/-- **Every five-bit word recurs in `√2`** under `OnesAndMoments`. -/
theorem all32_recur (hp : OnesAndMoments) {W : ℕ} (hW : W < 32) :
    ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W :=
  recur_of_count (by norm_num) (all32_freq hp hW)

end NormalNumbers.SqrtTwoRoutes.OnesPhase
