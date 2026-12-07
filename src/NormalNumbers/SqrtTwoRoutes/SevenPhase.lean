/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SqrtThirdWords

/-!
# Thirty five-bit words at linear frequency in `3 z` from a linear-scale moment premise

Certificate `seven_phase_pullback.py`.  `z` is ANY real; the target stream is `3 z`
(for `z = √2 / 3` it is `√2`).  Seven-bit Walsh sums of `z`: `T N = S_{0..6} N` (top),
`P N = Σ_{proper t} |S_t N|`.  `F W N` = starts `n < N` where the five-bit window of `3 z` is `W`.

* `cert` (kernel): for every `W < 32` except `14 = 01110` and `17 = 10001` there are seven-bit
  codes `b = bC W`, `r = rC W` of OPPOSITE parity with `((3 b + c) % 128) / 4 = W` and
  `((3 (129 r) + c) % 16384) / 512 = W` for every carry `c < 3`.  So the cylinder `b`, and the
  14-bit block `r r`, force `W` in `3 z` at the same start (`code_three`).
* `walsh_lower`: `N + s_v T - P ≤ 128 occ_v` (from `SqrtThirdWords.pen_eq`).
* `lag_le`: `lagc_7 N ≤ N + s T + 2` for either sign `s`: each lag-7 mismatch flips the rolling
  parity, so one of its two ends has parity `s`.
* `charge`: a start of `r` not followed by `r` again costs a lag-7 mismatch in the next seven
  starts: `occ_r N ≤ occ_{rr} N + 7 lagc_7 (N + 6)`.
* **`thirty`**: `N ≤ 57472 F W N + 449 P N + 3584` for every `N` and each of the 30 words.
* **`pair`**: `2 N ≤ 128 (F 14 N + F 17 N) + 2 P N` (direct codes `19`, `23` of opposite parity).

Application to `√2` (`z = √2 / 3`) under the OPEN premise `ProperSmall` (`900 P N ≤ N` at
arbitrarily large `N`): `thirty_freq`, `thirty_recur` (the 30 named words at linear frequency
along that sequence, hence recurrent in `√2`) and `pair_recur` (one of `01110`, `10001` recurs).
No lag hypothesis and no `√N`-scale cancellation is used; the arithmetic `√N` lag leg is not
needed here.  The method cannot separate `14` from `17` (seven-periodic parity ensembles
have all proper moments zero and miss one exceptional word after `× 3`; an ensemble statement,
not an irrational counterexample).
-/

namespace NormalNumbers.SqrtTwoRoutes.SevenPhase

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords

/-! ## The certificate -/

/-- Direct seven-bit codes. -/
def Btab : List ℕ := [0, 44, 3, 4, 48, 7, 8, 52, 11, 12, 56, 15, 16, 60, 19, 20, 64, 23, 24, 68,
  27, 28, 72, 31, 32, 76, 35, 36, 80, 39, 40, 84]
/-- Repeated seven-bit codes (unused at `14`, `17`). -/
def Rtab : List ℕ := [1, 86, 88, 5, 91, 92, 9, 10, 53, 13, 99, 100, 17, 103, 0, 21, 106, 0, 25,
  26, 69, 29, 115, 116, 33, 34, 77, 37, 38, 81, 41, 126]

def bC (W : ℕ) : ℕ := Btab.getD W 0
def rC (W : ℕ) : ℕ := Rtab.getD W 0

/-- The code `v` of width `a` sends every carry `c < 3` to the five-bit value `W`. -/
def sends (v a W : ℕ) : Prop := ∀ c < 3, ((3 * v + c) % 2 ^ a) / 2 ^ (a - 5) = W

instance (v a W : ℕ) : Decidable (sends v a W) := by unfold sends; infer_instance

/-- Bit `i` (most significant first) of a seven-bit code. -/
def wv (v i : ℕ) : ℕ := v / 2 ^ (6 - i) % 2

/-- Bit `i` of the 14-bit block `v v`. -/
def w14 (v i : ℕ) : ℕ := wv v (i % 7)

/-- The parity sign of a seven-bit code. -/
def sgnv (v : ℕ) : ℤ := ∏ i ∈ Finset.range 7, sg (wv v i)

theorem cert : ∀ W < 32, W ≠ 14 → W ≠ 17 →
    bC W < 128 ∧ rC W < 128 ∧ sends (bC W) 7 W ∧ sends (129 * rC W) 14 W ∧
      sgnv (bC W) = -sgnv (rC W) := by
  decide +kernel

theorem cert_pair : sends 19 7 14 ∧ sends 23 7 17 ∧ sgnv 19 = -sgnv 23 := by decide +kernel

/-- Teeth: the two exceptions are genuine; no opposite-parity direct/repeated pair exists. -/
theorem no_cert : ∀ W ∈ [14, 17], ∀ b < 128, sends b 7 W → ∀ r < 128, sends (129 * r) 14 W →
    sgnv b = sgnv r := by
  decide +kernel

theorem wv_lt (v i : ℕ) : wv v i < 2 := Nat.mod_lt _ (by norm_num)

theorem w14_lt (v i : ℕ) : w14 v i < 2 := wv_lt _ _

theorem sgnv_pm (v : ℕ) : sgnv v = 1 ∨ sgnv v = -1 := prod_pm _ (wv v) (wv_lt v)

theorem val7 (v : ℕ) (hv : v < 128) : ∑ k ∈ Finset.range 7, 2 ^ (7 - 1 - k) * wv v k = v := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wv]; norm_num; omega

theorem val14 (v : ℕ) (hv : v < 128) :
    ∑ k ∈ Finset.range 14, 2 ^ (14 - 1 - k) * w14 v k = 129 * v := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, w14, wv]; norm_num; omega

/-! ## Multiplication by three on one window -/

/-- If the `a`-bit window of `z` at `n` is `v`, the five-bit window of `3 z` at `n` is
`((3 v + c) % 2^a) / 2^(a-5)` for some carry `c < 3`. -/
theorem code_three (z : ℝ) (n : ℕ) {a : ℕ} (ha : 5 ≤ a) {v : ℕ}
    (hv : ⌊(2 : ℝ) ^ a * orb z n⌋ = v) :
    ∃ c < 3, code 5 ((2 : ℝ) ^ n * (3 * z)) = (((3 * v + c) % 2 ^ a) / 2 ^ (a - 5) : ℕ) := by
  set t := orb z n
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  set Q : ℝ := (2 : ℝ) ^ a
  have hQ : 0 < Q := by positivity
  rw [Int.floor_eq_iff] at hv
  push_cast at hv
  set s : ℕ := ⌊Q * (3 * t)⌋₊
  have hs1 : (s : ℝ) ≤ Q * (3 * t) := Nat.floor_le (by positivity)
  have hs2 : Q * (3 * t) < s + 1 := Nat.lt_floor_add_one _
  have hs3 : 3 * v ≤ s := by
    have : ((3 * v : ℕ) : ℝ) ≤ Q * (3 * t) := by push_cast; nlinarith [hv.1]
    exact Nat.le_floor this
  have hs4 : s < 3 * v + 3 := by
    have : Q * (3 * t) < ((3 * v + 3 : ℕ) : ℝ) := by push_cast; nlinarith [hv.2]
    exact_mod_cast (Nat.floor_lt (by positivity)).mpr this
  refine ⟨s - 3 * v, by omega, ?_⟩
  rw [show 3 * v + (s - 3 * v) = s by omega]
  -- `fract (2^n 3 z) = 3 t - q`, `q = s / 2^a`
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
  have e1 : (2 : ℝ) ^ n * (3 * z) = 3 * t + ((3 * ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) := by
    have : (2 : ℝ) ^ n * z = ⌊(2 : ℝ) ^ n * z⌋ + t := (Int.floor_add_fract _).symm
    push_cast; linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hfr : Int.fract ((2 : ℝ) ^ n * (3 * z)) = 3 * t - q := by
    rw [e1, Int.fract_add_intCast, Int.fract_eq_iff]
    refine ⟨?_, ?_, q, by push_cast; ring⟩
    · nlinarith
    · nlinarith
  unfold MenuCount.code
  rw [hfr]
  -- `Q (3 t - q) ∈ [r, r + 1)`
  have hX1 : (r : ℝ) ≤ Q * (3 * t - q) := by nlinarith
  have hX2 : Q * (3 * t - q) < r + 1 := by nlinarith
  set D : ℕ := 2 ^ (a - 5)
  have hQD : Q = 32 * D := by
    simp only [Q, D]; push_cast
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, show 5 + (a - 5) = a by omega]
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
  constructor <;> nlinarith

/-! ## Counting -/

variable (z : ℝ)

/-- Starts `n < N` where the five-bit window of `3 z` is `W`. -/
noncomputable def F (W N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => code 5 ((2 : ℝ) ^ n * (3 * z)) = W).card

/-- The top seven-bit Walsh sum of `z`. -/
noncomputable def T (N : ℕ) : ℤ := S (dg z) (Finset.range 7) N

/-- The proper seven-bit Walsh mass of `z`. -/
noncomputable def P (N : ℕ) : ℤ := ∑ t ∈ proper 7, |S (dg z) t N|

theorem window_of_digits {n a : ℕ} {w : ℕ → ℕ} {v : ℕ} (h : ∀ i < a, dg z (n + i) = w i)
    (hv : ∑ k ∈ Finset.range a, 2 ^ (a - 1 - k) * w k = v) :
    ⌊(2 : ℝ) ^ a * orb z n⌋ = v := by
  rw [floor_pow_orb, ← hv]
  push_cast
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- A forcing code of width `a` counts toward `F`. -/
theorem occ_le_F {a v W : ℕ} (ha : 5 ≤ a) (w : ℕ → ℕ)
    (hv : ∑ k ∈ Finset.range a, 2 ^ (a - 1 - k) * w k = v) (hs : sends v a W) (N : ℕ) :
    occW (dg z) a w N ≤ F z W N := by
  unfold occW F
  refine Finset.card_le_card fun n hn => ?_
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  obtain ⟨c, hc, hcode⟩ := code_three z n ha (window_of_digits z hn.2 hv)
  rw [hcode, hs c hc]

/-- **The Walsh lower bound** for one seven-bit code. -/
theorem walsh_lower (v N : ℕ) :
    (N : ℤ) + sgnv v * T z N - P z N ≤ 128 * occW (dg z) 7 (wv v) N := by
  have he := pen_eq (dg z) (dg_lt z) (k := 7) (by norm_num) (wv v) (wv_lt v) N
  have hP : Pen (dg z) 7 (wv v) N ≤ P z N := by
    unfold Pen P
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases prod_pm t (wv v) (wv_lt v) with h | h <;> rw [h] <;>
      simp only [one_mul, neg_mul, neg_neg] <;> [exact neg_le_abs _; exact le_abs_self _]
  unfold T sgnv
  norm_num at he
  linarith

/-- The rolling parity. -/
def u (d : ℕ → ℕ) (n : ℕ) : ℤ := ∏ i ∈ Finset.range 7, sg (d (n + i))

theorem u_pm (n : ℕ) : u (dg z) n = 1 ∨ u (dg z) n = -1 :=
  prod_pm _ (fun i => dg z (n + i)) (fun _ => dg_lt z _)

/-- **Lag-7 mismatches against one parity class**: `lagc_7 N ≤ N + s T + 2`. -/
theorem lag_le (s : ℤ) (hs : s = 1 ∨ s = -1) (N : ℕ) :
    (lagc (dg z) 7 N : ℤ) ≤ N + s * T z N + 2 := by
  classical
  set G := (Finset.range (N + 1)).filter fun n => u (dg z) n = s
  have hsum : (N : ℤ) + s * T z N = 2 * ((Finset.range N).filter fun n => u (dg z) n = s).card := by
    have : ∀ n, 1 + s * u (dg z) n = if u (dg z) n = s then 2 else 0 := by
      intro n
      rcases hs with rfl | rfl <;> rcases u_pm z n with h | h <;> simp [h]
    have h1 : (N : ℤ) + s * T z N = ∑ n ∈ Finset.range N, (1 + s * u (dg z) n) := by
      unfold T S; rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [u]
    rw [h1, Finset.sum_congr rfl fun n _ => this n, ← Finset.sum_filter]
    simp [mul_comm]
  have hG : (G.card : ℤ) ≤ ((Finset.range N).filter fun n => u (dg z) n = s).card + 1 := by
    have : G ⊆ ((Finset.range N).filter fun n => u (dg z) n = s) ∪ {N} := by
      intro n hn
      simp only [G, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      rcases Nat.lt_or_ge n N with h | h
      · exact Or.inl ⟨h, hn.2⟩
      · exact Or.inr (by omega)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at this
    exact_mod_cast this
  have hmis : lagc (dg z) 7 N ≤ 2 * G.card := by
    unfold lagc
    set M := (Finset.range N).filter fun n => dg z n ≠ dg z (n + 7)
    have hsub : M ⊆ G ∪ ((Finset.range N).filter fun n => u (dg z) (n + 1) = s) := by
      intro n hn
      simp only [M, Finset.mem_filter, Finset.mem_range] at hn
      have hch := (top_change (dg z) (dg_lt z) 7 n).mpr hn.2
      simp only [Finset.mem_union, G, Finset.mem_filter, Finset.mem_range]
      have h0 := u_pm z n
      have h1 := u_pm z (n + 1)
      have e : u (dg z) (n + 1) = ∏ i ∈ Finset.range 7, sg (dg z (n + 1 + i)) := rfl
      change u (dg z) n ≠ u (dg z) (n + 1) at hch
      rcases hs with rfl | rfl <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp_all <;> omega
    have hB : ((Finset.range N).filter fun n => u (dg z) (n + 1) = s).card ≤ G.card := by
      have : ((Finset.range N).filter fun n => u (dg z) (n + 1) = s).map
          ⟨(· + 1), add_left_injective 1⟩ ⊆ G := by
        intro m hm
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
          Finset.mem_range] at hm
        obtain ⟨n, ⟨hn, he⟩, rfl⟩ := hm
        simp only [G, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, he⟩
      simpa using Finset.card_le_card this
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have : (lagc (dg z) 7 N : ℤ) ≤ 2 * G.card := by exact_mod_cast hmis
  linarith

theorem lagc_add_le (N j : ℕ) : lagc (dg z) 7 (N + j) ≤ lagc (dg z) 7 N + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : lagc (dg z) 7 (N + j + 1) ≤ lagc (dg z) 7 (N + j) + 1 := by
      unfold lagc
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_le _ _
      · omega
    rw [← add_assoc]; omega

/-- **Charging**: `occ_r N ≤ occ_{rr} N + 7 lagc_7 (N + 6)`. -/
theorem charge (v N : ℕ) :
    occW (dg z) 7 (wv v) N ≤ occW (dg z) 14 (w14 v) N + 7 * lagc (dg z) 7 (N + 6) := by
  -- v4.36 port: the filters' instances are given explicitly (the ones `occW` unfolds to).  Under
  -- `classical` alone they elaborate to `Classical.propDecidable`, and the closing `convert` then
  -- compares instances by unfolding `dg z` (`Real` arithmetic is no longer irreducible here).
  letI : DecidablePred fun n => ∀ i < 7, dg z (n + i) = wv v i := fun n =>
    @Nat.decidableBallLT _ _ fun _ _ => instDecidableEqNat _ _
  letI : DecidablePred fun n => ∀ i < 14, dg z (n + i) = w14 v i := fun n =>
    @Nat.decidableBallLT _ _ fun _ _ => instDecidableEqNat _ _
  classical
  unfold occW
  set Sr := (Finset.range N).filter fun n => ∀ i < 7, dg z (n + i) = wv v i
  set C := (Finset.range N).filter fun n => ∀ i < 14, dg z (n + i) = w14 v i
  set Mi : ℕ → Finset ℕ := fun i =>
    (Finset.range N).filter fun n => dg z (n + i) ≠ dg z (n + i + 7)
  have hsub : Sr ⊆ C ∪ (Finset.range 7).biUnion Mi := by
    intro n hn
    simp only [Sr, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_union, C, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Mi]
    by_cases hc : ∀ i < 14, dg z (n + i) = w14 v i
    · exact Or.inl ⟨hn.1, hc⟩
    · right
      push Not at hc
      obtain ⟨j, hj, hne⟩ := hc
      have hj7 : 7 ≤ j := by
        by_contra h
        apply hne; rw [hn.2 j (by omega)]; unfold w14; rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨j - 7, by omega, hn.1, fun heq => hne ?_⟩
      rw [show n + j = n + (j - 7) + 7 by omega, ← heq, hn.2 (j - 7) (by omega)]
      unfold w14
      congr 1; omega
  have hMi : ∀ i ∈ Finset.range 7, (Mi i).card ≤ lagc (dg z) 7 (N + 6) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold lagc
    have : (Mi i).map ⟨(· + i), add_left_injective i⟩ ⊆
        (Finset.range (N + 6)).filter fun n => dg z n ≠ dg z (n + 7) := by
      intro m hm
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Mi, Finset.mem_filter,
        Finset.mem_range] at hm
      obtain ⟨n, ⟨hn, hne⟩, rfl⟩ := hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
    simpa using Finset.card_le_card this
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := (Finset.card_biUnion_le (s := Finset.range 7) (t := Mi)).trans
    (Finset.sum_le_sum hMi)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  -- v4.36 port: with matching instances `convert` closes the goal itself.
  convert (show Sr.card ≤ C.card + 7 * lagc (dg z) 7 (N + 6) by omega) using 3

/-! ## The two inequalities -/

/-- **Thirty words**: `N ≤ 57472 F_W N + 449 P N + 3584` for every `N`. -/
theorem thirty {W : ℕ} (hW : W < 32) (h14 : W ≠ 14) (h17 : W ≠ 17) (N : ℕ) :
    (N : ℤ) ≤ 57472 * F z W N + 449 * P z N + 3584 := by
  obtain ⟨hb, hr, hsb, hsr, hpar⟩ := cert W hW h14 h17
  set b := bC W
  set r := rC W
  have i1 := walsh_lower z b N
  have i2 := walsh_lower z r N
  have hFb : occW (dg z) 7 (wv b) N ≤ F z W N := occ_le_F z (by norm_num) _ (val7 b hb) hsb N
  have hFr : occW (dg z) 14 (w14 r) N ≤ F z W N :=
    occ_le_F z (by norm_num) _ (val14 r hr) hsr N
  have hc := charge z r N
  have hl := lagc_add_le z N 6
  have hlag := lag_le z (sgnv b) (sgnv_pm b) N
  have hFb' : (occW (dg z) 7 (wv b) N : ℤ) ≤ F z W N := by exact_mod_cast hFb
  have hcr : (occW (dg z) 7 (wv r) N : ℤ) ≤ F z W N + 7 * (lagc (dg z) 7 N + 6) := by
    have : occW (dg z) 7 (wv r) N ≤ F z W N + 7 * (lagc (dg z) 7 N + 6) := by omega
    exact_mod_cast this
  rw [hpar] at i1 hlag
  linarith

/-- **The exceptional pair**: `2 N ≤ 128 (F 14 N + F 17 N) + 2 P N`. -/
theorem pair (N : ℕ) : 2 * (N : ℤ) ≤ 128 * (F z 14 N + F z 17 N) + 2 * P z N := by
  obtain ⟨h14, h17, hpar⟩ := cert_pair
  have i1 := walsh_lower z 19 N
  have i2 := walsh_lower z 23 N
  have f1 : (occW (dg z) 7 (wv 19) N : ℤ) ≤ F z 14 N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 19 (by norm_num)) h14 N
  have f2 : (occW (dg z) 7 (wv 23) N : ℤ) ≤ F z 17 N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 23 (by norm_num)) h17 N
  rw [hpar] at i1
  linarith

/-- **The minority bound** (unconditional, any real `z`): each of `14`, `17` has
`lagc_7 N - 2 - P N ≤ 128 F N`, through the parity class OPPOSITE to the one `pair` uses. -/
theorem minority (N : ℕ) :
    (lagc (dg z) 7 N : ℤ) - 2 - P z N ≤ 128 * F z 14 N ∧
      (lagc (dg z) 7 N : ℤ) - 2 - P z N ≤ 128 * F z 17 N := by
  obtain ⟨h14, h17, hpar⟩ := cert_pair
  have i1 := walsh_lower z 19 N
  have i2 := walsh_lower z 23 N
  have f1 : (occW (dg z) 7 (wv 19) N : ℤ) ≤ F z 14 N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 19 (by norm_num)) h14 N
  have f2 : (occW (dg z) 7 (wv 23) N : ℤ) ≤ F z 17 N := by
    exact_mod_cast occ_le_F z (by norm_num) _ (val7 23 (by norm_num)) h17 N
  have l1 := lag_le z (sgnv 19) (sgnv_pm 19) N
  have l2 := lag_le z (sgnv 23) (sgnv_pm 23) N
  constructor <;> linarith

/-! ## `√2` under the linear-scale premise -/

/-- **OPEN premise**: the proper seven-bit Walsh mass of `√2 / 3` is at most `N / 900` at
arbitrarily large `N` (implied by `P = o(N)` along one unbounded sequence). -/
def ProperSmall : Prop := ∀ L : ℕ, ∃ N ≥ L, 900 * P SqrtThirdLag.z N ≤ N

theorem three_z : 3 * SqrtThirdLag.z = Real.sqrt 2 := by unfold SqrtThirdLag.z; ring

/-- Linear frequency of the thirty words in `√2` along the premise's sequence. -/
theorem thirty_freq (h : ProperSmall) {W : ℕ} (hW : W < 32) (h14 : W ≠ 14) (h17 : W ≠ 17)
    (L : ℕ) : ∃ N ≥ L, (N : ℤ) ≤ 114944 * F SqrtThirdLag.z W N + 7168 := by
  obtain ⟨N, hN, hP⟩ := h L
  refine ⟨N, hN, ?_⟩
  have := thirty SqrtThirdLag.z hW h14 h17 N
  have hP0 : 0 ≤ P SqrtThirdLag.z N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem recur_of_count {W : ℕ} {a c : ℤ} (ha : 0 < a)
    (h : ∀ L : ℕ, ∃ N ≥ L, (N : ℤ) ≤ a * F SqrtThirdLag.z W N + c) :
    ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  intro L
  obtain ⟨N, hN, hF⟩ := h (a.toNat * (L + 1) + c.toNat + 1)
  have hL : L < F SqrtThirdLag.z W N := by
    by_contra hc
    push Not at hc
    have h1 : (N : ℤ) ≥ a.toNat * (L + 1) + c.toNat + 1 := by exact_mod_cast hN
    have h2 : (F SqrtThirdLag.z W N : ℤ) ≤ L := by exact_mod_cast hc
    have h3 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
    have h4 : c ≤ c.toNat := Int.self_le_toNat c
    nlinarith
  set G := (Finset.range N).filter fun n => code 5 ((2 : ℝ) ^ n * (3 * SqrtThirdLag.z)) = W
  have : ¬ G ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp only [Finset.card_range] at this
    have hG : G.card = F SqrtThirdLag.z W N := rfl
    omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  refine ⟨n, by simpa using hnL, ?_⟩
  have := (Finset.mem_filter.mp hn).2
  rwa [three_z] at this

/-- **Thirty named five-bit words recur in `√2`** under `ProperSmall`. -/
theorem thirty_recur (h : ProperSmall) {W : ℕ} (hW : W < 32) (h14 : W ≠ 14) (h17 : W ≠ 17) :
    ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W :=
  recur_of_count (by norm_num) (thirty_freq h hW h14 h17)

/-- **One of `01110`, `10001` recurs in `√2`** under `ProperSmall`. -/
theorem pair_recur (h : ProperSmall) :
    (∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = 14) ∨
      ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = 17 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨L1, h1⟩, ⟨L2, h2⟩⟩ := hc
  have bound (W L0 : ℕ) (hW : ∀ n ≥ L0, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) ≠ W) (N : ℕ) :
      F SqrtThirdLag.z W N ≤ L0 := by
    unfold F
    calc _ ≤ (Finset.range L0).card := Finset.card_le_card fun n hn => by
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
            by_contra hge; push Not at hge
            exact hW n hge (by rw [← three_z]; exact hn.2)
      _ = L0 := Finset.card_range _
  obtain ⟨N, hN, hP⟩ := h (128 * (L1 + L2) + 1)
  have hp := pair SqrtThirdLag.z N
  have b1 : (F SqrtThirdLag.z 14 N : ℤ) ≤ L1 := by exact_mod_cast bound 14 L1 h1 N
  have b2 : (F SqrtThirdLag.z 17 N : ℤ) ≤ L2 := by exact_mod_cast bound 17 L2 h2 N
  have hN' : ((128 * (L1 + L2) + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
  have hP' : 900 * P SqrtThirdLag.z N ≤ N := hP
  push_cast at hN'
  linarith

/-- Unbounded counts give recurrence in `√2`. -/
theorem recur_of_unbounded {W : ℕ} (h : ∀ B : ℕ, ∃ N, B ≤ F SqrtThirdLag.z W N) :
    ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  intro L
  obtain ⟨N, hN⟩ := h (L + 1)
  set G := (Finset.range N).filter fun n => code 5 ((2 : ℝ) ^ n * (3 * SqrtThirdLag.z)) = W
  have hG : G.card = F SqrtThirdLag.z W N := rfl
  have : ¬ G ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp only [Finset.card_range] at this; omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  refine ⟨n, by simpa using hnL, ?_⟩
  have := (Finset.mem_filter.mp hn).2
  rwa [three_z] at this

/-- **OPEN premise** for the pair: at arbitrarily large margins, the lag-7 mismatches of
`√2 / 3` exceed its proper seven-bit Walsh mass. -/
def LagBeatsP : Prop :=
  ∀ B : ℕ, ∃ N, (P SqrtThirdLag.z N : ℤ) + B ≤ lagc (dg SqrtThirdLag.z) 7 N

/-- **Under `LagBeatsP`, both `01110` and `10001` recur in `√2`.**  With `ProperSmall` this
gives all 32 five-bit words.  By `changes_le_lag`, `LagBeatsP` follows from digit changes of
the quadratic irrational `127 √2 / 3 - 59` exceeding `2 P + ω(1)` along one sequence. -/
theorem pair_recur_of_lag (h : LagBeatsP) :
    (∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = 14) ∧
      ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = 17 := by
  have key (W : ℕ) (hW : ∀ N, (lagc (dg SqrtThirdLag.z) 7 N : ℤ) - 2 - P SqrtThirdLag.z N ≤
      128 * F SqrtThirdLag.z W N) : ∀ B : ℕ, ∃ N, B ≤ F SqrtThirdLag.z W N := by
    intro B
    obtain ⟨N, hN⟩ := h (128 * B + 2)
    refine ⟨N, ?_⟩
    have := hW N
    have : (B : ℤ) ≤ F SqrtThirdLag.z W N := by push_cast at hN; linarith
    exact_mod_cast this
  exact ⟨recur_of_unbounded (key 14 fun N => (minority SqrtThirdLag.z N).1),
    recur_of_unbounded (key 17 fun N => (minority SqrtThirdLag.z N).2)⟩

end NormalNumbers.SqrtTwoRoutes.SevenPhase
