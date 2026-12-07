/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenPhase

/-!
# Multiplying by seven: all 32 five-bit words from ONE linear-scale moment premise

Generalizes the `SevenPhase` mechanism to any multiplier `M`
and code width `k`.  `z` is any real and the target stream is `M z`.  `T_k`, `P_k` are the top
and proper `k`-bit Walsh sums of `z`; `FM z M W N` counts starts `n < N` where the five-bit window
of `M z` is `W`.

Width-generic tools: `valk`, `val2k` (binary values), `code_mult` (the five-bit window of `M z`
from an `a`-bit window of `z`, carries `c < M`), `walsh_lower_k`, `lag_le_k`, `charge_k`.

* **`cert7`** (kernel): at `M = 7`, `k = 8` (the minimal width, since `7 · 2^(-7) > 2^(-5)`)
  EVERY `W < 32` has a direct code `b` and a repeated code `r` (block `r r` of width 16) of
  opposite parity, each forcing `W` in `7 z` for every carry `c < 7`.  At `M = 3`, `k = 7` the
  words `01110`, `10001` have no such pair (`SevenPhase.no_cert`); here there is no exception.
* **`all32_seven`**: `2 N ≤ 524800 F_W + 2050 P_8 + 18432` for every `N`, every `W < 32`,
  every real `z` (target `7 z`).
* Application, `z = √2 / 7`, `7 z = √2`: under the OPEN premise `ProperSmall8`
  (`2100 P_8 N ≤ N` at arbitrarily large `N`), `sqrt_two_freq` (`N ≤ 524800 F_W + 18432` along
  that sequence) and `sqrt_two_recur`: every five-bit word of `√2` recurs with linear count.

Weight.  `P_8 = o(N)` is order-8 equidistribution of `√2 / 7` with the top character exempt; it
is open.  It is a DIFFERENT assumption from `OnesPhase.OnesAndMoments` (moments of `√2 / 3`
plus the ones count of `√2`): neither implication is established, and the number of displayed
premises does not order their strength.  What is structural: the `× 3` width-7
residue `14/17` has no `× 7` analogue at width 8.  Numerics: `experiments/sqrt_third_lag/
multiplier_phases.py` (exceptions per multiplier and width), `times7_check.py` (known answer on
real digits of `√2 / 7`, with a shifted-code control).
-/

namespace NormalNumbers.SqrtTwoRoutes.MultPhase

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase

/-! ## Bits at width `k` -/

/-- Bit `i` (most significant first) of a `k`-bit code. -/
def wk (k v i : ℕ) : ℕ := v / 2 ^ (k - 1 - i) % 2

/-- Bit `i` of the `2k`-bit block `v v`. -/
def wk2 (k v i : ℕ) : ℕ := wk k v (i % k)

/-- The parity sign of a `k`-bit code. -/
def sgnk (k v : ℕ) : ℤ := ∏ i ∈ Finset.range k, sg (wk k v i)

/-- The code `v` of width `a` sends every carry `c < M` to the five-bit value `W` under `× M`. -/
def sendsM (M v a W : ℕ) : Prop := ∀ c < M, ((M * v + c) % 2 ^ a) / 2 ^ (a - 5) = W

instance (M v a W : ℕ) : Decidable (sendsM M v a W) := by unfold sendsM; infer_instance

theorem wk_lt (k v i : ℕ) : wk k v i < 2 := Nat.mod_lt _ (by norm_num)

theorem wk2_lt (k v i : ℕ) : wk2 k v i < 2 := wk_lt _ _ _

theorem sgnk_pm (k v : ℕ) : sgnk k v = 1 ∨ sgnk k v = -1 := prod_pm _ (wk k v) (wk_lt k v)

theorem valk : ∀ (k v : ℕ), v < 2 ^ k → ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * wk k v i = v
  | 0, v, hv => by simp at hv; simp [hv]
  | k + 1, v, hv => by
    rw [Finset.sum_range_succ]
    have ih := valk k (v / 2) (by rw [pow_succ] at hv; omega)
    have e : ∑ i ∈ Finset.range k, 2 ^ (k + 1 - 1 - i) * wk (k + 1) v i =
        2 * ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * wk k (v / 2) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      unfold wk
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul,
        show 2 ^ (k - 1 - i) * 2 = 2 * 2 ^ (k - 1 - i) by ring]
      ring
    rw [e, ih]
    unfold wk
    simp only [show k + 1 - 1 - k = 0 by omega, pow_zero, Nat.div_one, one_mul]
    omega

theorem val2k (k v : ℕ) (hv : v < 2 ^ k) :
    ∑ i ∈ Finset.range (2 * k), 2 ^ (2 * k - 1 - i) * wk2 k v i = (2 ^ k + 1) * v := by
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range k, 2 ^ (k + k - 1 - i) * wk2 k v i =
      2 ^ k * ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * wk k v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    unfold wk2
    rw [Nat.mod_eq_of_lt hi, show k + k - 1 - i = k + (k - 1 - i) by omega, pow_add]
    ring
  have h2 : ∑ i ∈ Finset.range k, 2 ^ (k + k - 1 - (k + i)) * wk2 k v (k + i) =
      ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * wk k v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    unfold wk2
    rw [show k + k - 1 - (k + i) = k - 1 - i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  rw [h1, h2, valk k v hv]
  ring

/-! ## Multiplication by `M` on one window -/

/-- If the `a`-bit window of `z` at `n` is `v`, the five-bit window of `M z` at `n` is
`((M v + c) % 2^a) / 2^(a-5)` for some carry `c < M`. -/
theorem code_mult (z : ℝ) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {a : ℕ} (ha : 5 ≤ a) {v : ℕ}
    (hv : ⌊(2 : ℝ) ^ a * orb z n⌋ = v) :
    ∃ c < M, code 5 ((2 : ℝ) ^ n * (M * z)) = (((M * v + c) % 2 ^ a) / 2 ^ (a - 5) : ℕ) := by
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

/-! ## Counting at width `k` -/

variable (z : ℝ)

/-- Starts `n < N` where the five-bit window of `M z` is `W`. -/
noncomputable def FM (M W N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => code 5 ((2 : ℝ) ^ n * (M * z)) = W).card

/-- The top `k`-bit Walsh sum of `z`. -/
noncomputable def Tk (k N : ℕ) : ℤ := S (dg z) (Finset.range k) N

/-- The proper `k`-bit Walsh mass of `z`. -/
noncomputable def Pk (k N : ℕ) : ℤ := ∑ t ∈ proper k, |S (dg z) t N|

theorem Pk_nonneg (k N : ℕ) : 0 ≤ Pk z k N := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem occ_le_FM {M a v W : ℕ} (hM : 1 ≤ M) (ha : 5 ≤ a) (w : ℕ → ℕ)
    (hv : ∑ i ∈ Finset.range a, 2 ^ (a - 1 - i) * w i = v) (hs : sendsM M v a W) (N : ℕ) :
    occW (dg z) a w N ≤ FM z M W N := by
  unfold occW FM
  refine Finset.card_le_card fun n hn => ?_
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  obtain ⟨c, hc, hcode⟩ := code_mult z n hM ha (window_of_digits z hn.2 hv)
  rw [hcode, hs c hc]

theorem walsh_lower_k {k : ℕ} (hk : 1 ≤ k) (v N : ℕ) :
    (N : ℤ) + sgnk k v * Tk z k N - Pk z k N ≤ 2 ^ k * occW (dg z) k (wk k v) N := by
  have he := pen_eq (dg z) (dg_lt z) hk (wk k v) (wk_lt k v) N
  have hP : Pen (dg z) k (wk k v) N ≤ Pk z k N := by
    unfold Pen Pk
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases prod_pm t (wk k v) (wk_lt k v) with h | h <;> rw [h] <;>
      simp only [one_mul, neg_mul, neg_neg] <;> [exact neg_le_abs _; exact le_abs_self _]
  unfold Tk sgnk
  linarith

/-- The rolling parity at width `k`. -/
def uk (k : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℤ := ∏ i ∈ Finset.range k, sg (d (n + i))

theorem uk_pm (k n : ℕ) : uk k (dg z) n = 1 ∨ uk k (dg z) n = -1 :=
  prod_pm _ (fun i => dg z (n + i)) (fun _ => dg_lt z _)

theorem lag_le_k (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) (N : ℕ) :
    (lagc (dg z) k N : ℤ) ≤ N + s * Tk z k N + 2 := by
  classical
  set G := (Finset.range (N + 1)).filter fun n => uk k (dg z) n = s
  have hsum : (N : ℤ) + s * Tk z k N =
      2 * ((Finset.range N).filter fun n => uk k (dg z) n = s).card := by
    have : ∀ n, 1 + s * uk k (dg z) n = if uk k (dg z) n = s then 2 else 0 := by
      intro n
      rcases hs with rfl | rfl <;> rcases uk_pm z k n with h | h <;> simp [h]
    have h1 : (N : ℤ) + s * Tk z k N = ∑ n ∈ Finset.range N, (1 + s * uk k (dg z) n) := by
      unfold Tk S; rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [uk]
    rw [h1, Finset.sum_congr rfl fun n _ => this n, ← Finset.sum_filter]
    simp [mul_comm]
  have hG : (G.card : ℤ) ≤ ((Finset.range N).filter fun n => uk k (dg z) n = s).card + 1 := by
    have : G ⊆ ((Finset.range N).filter fun n => uk k (dg z) n = s) ∪ {N} := by
      intro n hn
      simp only [G, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      rcases Nat.lt_or_ge n N with h | h
      · exact Or.inl ⟨h, hn.2⟩
      · exact Or.inr (by omega)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at this
    exact_mod_cast this
  have hmis : lagc (dg z) k N ≤ 2 * G.card := by
    unfold lagc
    set Mm := (Finset.range N).filter fun n => dg z n ≠ dg z (n + k)
    have hsub : Mm ⊆ G ∪ ((Finset.range N).filter fun n => uk k (dg z) (n + 1) = s) := by
      intro n hn
      simp only [Mm, Finset.mem_filter, Finset.mem_range] at hn
      have hch := (top_change (dg z) (dg_lt z) k n).mpr hn.2
      simp only [Finset.mem_union, G, Finset.mem_filter, Finset.mem_range]
      have h0 := uk_pm z k n
      have h1 := uk_pm z k (n + 1)
      change uk k (dg z) n ≠ uk k (dg z) (n + 1) at hch
      rcases hs with rfl | rfl <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp_all <;> omega
    have hB : ((Finset.range N).filter fun n => uk k (dg z) (n + 1) = s).card ≤ G.card := by
      have : ((Finset.range N).filter fun n => uk k (dg z) (n + 1) = s).map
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
  have : (lagc (dg z) k N : ℤ) ≤ 2 * G.card := by exact_mod_cast hmis
  linarith

theorem lagc_add_le_k (k N j : ℕ) : lagc (dg z) k (N + j) ≤ lagc (dg z) k N + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : lagc (dg z) k (N + j + 1) ≤ lagc (dg z) k (N + j) + 1 := by
      unfold lagc
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_le _ _
      · omega
    rw [← add_assoc]; omega

/-- **Charging** at width `k`: `occ_r N ≤ occ_{rr} N + k lagc_k (N + k - 1)`. -/
theorem charge_k {k : ℕ} (hk : 1 ≤ k) (v N : ℕ) :
    occW (dg z) k (wk k v) N ≤
      occW (dg z) (2 * k) (wk2 k v) N + k * lagc (dg z) k (N + (k - 1)) := by
  classical
  unfold occW
  set Sr := (Finset.range N).filter fun n => ∀ i < k, dg z (n + i) = wk k v i
  set C := (Finset.range N).filter fun n => ∀ i < 2 * k, dg z (n + i) = wk2 k v i
  set Mi : ℕ → Finset ℕ := fun i =>
    (Finset.range N).filter fun n => dg z (n + i) ≠ dg z (n + i + k)
  have hsub : Sr ⊆ C ∪ (Finset.range k).biUnion Mi := by
    intro n hn
    simp only [Sr, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_union, C, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Mi]
    by_cases hc : ∀ i < 2 * k, dg z (n + i) = wk2 k v i
    · exact Or.inl ⟨hn.1, hc⟩
    · right
      push Not at hc
      obtain ⟨j, hj, hne⟩ := hc
      have hjk : k ≤ j := by
        by_contra h
        apply hne; rw [hn.2 j (by omega)]; unfold wk2; rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨j - k, by omega, hn.1, fun heq => hne ?_⟩
      rw [show n + j = n + (j - k) + k by omega, ← heq, hn.2 (j - k) (by omega)]
      unfold wk2
      congr 1
      rw [show j = (j - k) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hMi : ∀ i ∈ Finset.range k, (Mi i).card ≤ lagc (dg z) k (N + (k - 1)) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold lagc
    have : (Mi i).map ⟨(· + i), add_left_injective i⟩ ⊆
        (Finset.range (N + (k - 1))).filter fun n => dg z n ≠ dg z (n + k) := by
      intro m hm
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Mi, Finset.mem_filter,
        Finset.mem_range] at hm
      obtain ⟨n, ⟨hn, hne⟩, rfl⟩ := hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
    simpa using Finset.card_le_card this
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := (Finset.card_biUnion_le (s := Finset.range k) (t := Mi)).trans
    (Finset.sum_le_sum hMi)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  convert (show Sr.card ≤ C.card + k * lagc (dg z) k (N + (k - 1)) by omega) using 3

/-! ## Multiplying by seven at width eight -/

/-- Direct eight-bit codes for `× 7`. -/
def B7 : List ℕ := [0, 111, 39, 40, 151, 79, 7, 8, 119, 47, 48, 159, 87, 15, 16, 127, 55, 56, 167,
  95, 23, 24, 135, 63, 64, 175, 103, 31, 32, 143, 71, 72]
/-- Repeated eight-bit codes for `× 7`. -/
def R7 : List ℕ := [1, 2, 76, 4, 5, 6, 80, 9, 82, 120, 121, 13, 51, 52, 17, 18, 92, 20, 57, 22,
  133, 25, 26, 100, 101, 138, 30, 68, 33, 34, 35, 109]

def b7 (W : ℕ) : ℕ := B7.getD W 0
def r7 (W : ℕ) : ℕ := R7.getD W 0

theorem cert7 : ∀ W < 32, b7 W < 256 ∧ r7 W < 256 ∧ sendsM 7 (b7 W) 8 W ∧
    sendsM 7 (257 * r7 W) 16 W ∧ sgnk 8 (b7 W) = -sgnk 8 (r7 W) := by
  decide +kernel

/-- **All 32 five-bit words of `7 z`**: `2 N ≤ 524800 F_W + 2050 P_8 + 18432`, any real `z`. -/
theorem all32_seven {W : ℕ} (hW : W < 32) (N : ℕ) :
    2 * (N : ℤ) ≤ 524800 * FM z 7 W N + 2050 * Pk z 8 N + 18432 := by
  obtain ⟨hb, hr, hsb, hsr, hpar⟩ := cert7 W hW
  set b := b7 W
  set r := r7 W
  have i1 := walsh_lower_k z (k := 8) (by norm_num) b N
  have i2 := walsh_lower_k z (k := 8) (by norm_num) r N
  have hFb : (occW (dg z) 8 (wk 8 b) N : ℤ) ≤ FM z 7 W N := by
    exact_mod_cast occ_le_FM z (M := 7) (by norm_num) (by norm_num) _ (valk 8 b hb) hsb N
  have hFr : (occW (dg z) 16 (wk2 8 r) N : ℤ) ≤ FM z 7 W N := by
    exact_mod_cast occ_le_FM z (M := 7) (by norm_num) (by norm_num) _
      (by have := val2k 8 r hr; norm_num at this ⊢; exact this) hsr N
  have hc := charge_k z (k := 8) (by norm_num) r N
  have hl := lagc_add_le_k z 8 N 7
  have hlag := lag_le_k z 8 (sgnk 8 b) (sgnk_pm 8 b) N
  have hcr : (occW (dg z) 8 (wk 8 r) N : ℤ) ≤ FM z 7 W N + 8 * (lagc (dg z) 8 N + 7) := by
    have h2 : (occW (dg z) 8 (wk 8 r) N : ℤ) ≤
        occW (dg z) 16 (wk2 8 r) N + 8 * lagc (dg z) 8 (N + 7) := by
      exact_mod_cast hc
    have h3 : (lagc (dg z) 8 (N + 7) : ℤ) ≤ lagc (dg z) 8 N + 7 := by exact_mod_cast hl
    linarith
  rw [hpar] at i1 hlag
  norm_num at i1 i2
  linarith

/-! ## `√2` -/

/-- `z₇ = √2 / 7`. -/
noncomputable def z7 : ℝ := Real.sqrt 2 / 7

theorem seven_z : (7 : ℕ) * z7 = Real.sqrt 2 := by unfold z7; push_cast; ring

/-- **OPEN premise**: the proper eight-bit Walsh mass of `√2 / 7` is at most `N / 2100` at
arbitrarily large `N` (implied by `P_8 = o(N)` along one unbounded sequence). -/
def ProperSmall8 : Prop := ∀ L : ℕ, ∃ N ≥ L, 2100 * Pk z7 8 N ≤ N

theorem sqrt_two_freq (h : ProperSmall8) {W : ℕ} (hW : W < 32) (L : ℕ) :
    ∃ N ≥ L, (N : ℤ) ≤ 524800 * FM z7 7 W N + 18432 := by
  obtain ⟨N, hN, hP⟩ := h L
  refine ⟨N, hN, ?_⟩
  have := all32_seven z7 hW N
  have := Pk_nonneg z7 8 N
  linarith

/-- **Every five-bit word recurs in `√2`** under the single premise `ProperSmall8`. -/
theorem sqrt_two_recur (h : ProperSmall8) {W : ℕ} (hW : W < 32) :
    ∀ L : ℕ, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  intro L
  obtain ⟨N, hN, hF⟩ := sqrt_two_freq h hW (524800 * (L + 1) + 18432 + 1)
  have hL : L < FM z7 7 W N := by
    by_contra hc
    push Not at hc
    have h1 : ((524800 * (L + 1) + 18432 + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    have h2 : (FM z7 7 W N : ℤ) ≤ L := by exact_mod_cast hc
    push_cast at h1
    linarith
  set G := (Finset.range N).filter fun n => code 5 ((2 : ℝ) ^ n * ((7 : ℕ) * z7)) = W
  have hG : G.card = FM z7 7 W N := rfl
  have : ¬ G ⊆ Finset.range L := fun hs => by
    have := Finset.card_le_card hs; simp only [Finset.card_range] at this; omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  refine ⟨n, by simpa using hnL, ?_⟩
  have := (Finset.mem_filter.mp hn).2
  rwa [seven_z] at this

end NormalNumbers.SqrtTwoRoutes.MultPhase
