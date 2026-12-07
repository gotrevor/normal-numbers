/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TranslateAggregate
import NormalNumbers.SqrtTwoRoutes.PowThreeCells
import NormalNumbers.SqrtTwoRoutes.TripleCountFive
import NormalNumbers.SqrtTwoRoutes.HexCount

/-!
# Each of the five aggregated statistics is needed

`TranslateRecurrence.member_of_rotated` forces a fully recurrent member of `x, 3x, 5x` from five
statistics (`Stat`): the ones counts of `x`, `3x`, `5x` (`S1`, `S3`, `S5`) and, for `m = 1, 3`,
the total ones count of the four streams `m x + j/15`, `j ∈ {1, 2, 4, 8}` (`R1`, `R3`).  Here
every one of the five is shown to be needed: for each `d` there is an `x` for which the other
four hold at arbitrarily large `N` (in fact EXACTLY balanced at every multiple of the block
length), while no member of the trio has all eight triples recurrent.

The witnesses are block reals `x = blockReal p (sel IsPow2 W W')` (block `k` is `W'` when `k`
is a power of two, else `W`), checked by a single generic argument (`drop_of_checks`):

* `stream_eq`: when every one of the eleven streams `m W + j (2^p - 1)/15` has the same integer
  part for `W` and `W'`, the stream `m x + j/15` is that integer plus a block real, so its
  digits are read block by block (`ones_blocks`);
* `missing`: a triple absent from every pair of adjacent blocks never occurs (`dg_two`,
  `tv_two`);
* the retained statistics are exactly balanced per block, the dropped one is not (`teeth`).

Instances: `drop_S1`, `drop_S3`, `drop_S5`, `drop_R1`, `drop_R3`, all irrational (`W ≠ W'`),
collected in `each_needed`; the words are from
`rotated_drop_blocks.py`: 16-bit words `A, B` used as `AB` or `BA` for `S1`, `R1`, `R3`
(`p = 32`), a 4-bit and a 24-bit word for `S3` (`p = 28`), a 168-bit word and its rotation by
`96` for `S5`.  `ninth` is the rational illustration `x = 1/9` for `R3`.  Per-block surplus of
the dropped statistic (`teeth`): `8, 12, 40, 12, 22` for `S1, S3, S5, R1, R3`.  No nonconverse
of `member_of_rotated` beyond these deletions is claimed.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RotatedSharp

open NormalNumbers TriplePin OnesTransfer UniversalEscapeWord TranslateRecurrence PeriodicSound
  DiophantineControl PowThreeCells

/-! ## The five statistics -/

/-- The statistics of `member_of_rotated`. -/
inductive Stat
  | S1 | S3 | S5 | R1 | R3
  deriving DecidableEq

/-- Balance of the plain stream `m x`. -/
def plainOk (m : ℕ) (x : ℝ) (N : ℕ) : Prop :=
  |(onesCount ((m : ℝ) * x) N : ℝ) - N / 2| ≤ N / 215

/-- Balance of the total of the four translate streams `m x + j/15`. -/
def rotOk (m : ℕ) (x : ℝ) (N : ℕ) : Prop :=
  |((onesCount (stream m 1 x) N + onesCount (stream m 2 x) N +
    onesCount (stream m 4 x) N + onesCount (stream m 8 x) N : ℕ) : ℝ) - 2 * N| ≤ 4 * N / 215

/-- Statistic `s` holds for `x` at `N`. -/
def Stat.holds : Stat → ℝ → ℕ → Prop
  | .S1 => plainOk 1
  | .S3 => plainOk 3
  | .S5 => plainOk 5
  | .R1 => rotOk 1
  | .R3 => rotOk 3

/-- Some member of the trio has all eight triples recurrent. -/
def Member (x : ℝ) : Prop :=
  (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t

/-- `member_of_rotated` in terms of `Stat`. -/
theorem member_of_holds {x : ℝ} (h : ∀ L : ℕ, ∃ N ≥ L, ∀ s : Stat, s.holds x N) : Member x := by
  apply member_of_rotated
  intro L
  obtain ⟨N, hN, hs⟩ := h L
  refine ⟨N, hN, fun m hm => ?_, fun m hm => ?_⟩
  · rcases hm with rfl | rfl | rfl
    exacts [hs .S1, hs .S3, hs .S5]
  · rcases hm with rfl | rfl
    exacts [hs .R1, hs .R3]

/-! ## Block reals with integer parts -/

/-- `m · x_D + c/(2^p - 1) = h + x_U` when `m D_k + c = h (2^p - 1) + U_k` for every block. -/
theorem affine_blockReal {p : ℕ} (hp : 1 ≤ p) {D U : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ p)
    (hU : ∀ k, U k + 2 ≤ 2 ^ p) (m c h : ℕ)
    (hk : ∀ k, m * D k + c = h * (2 ^ p - 1) + U k) :
    (m : ℝ) * blockReal p D + c / (2 ^ p - 1) = h + blockReal p U := by
  have h1 := two_pow_gt_one hp
  have hcast : ∀ k, (m : ℝ) * D k + c = h * ((2 : ℝ) ^ p - 1) + U k := fun k => by
    have hle : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have e : ((m * D k + c : ℕ) : ℝ) = ((h * (2 ^ p - 1) + U k : ℕ) : ℝ) := by rw [hk k]
    push_cast [hle] at e
    linarith
  unfold blockReal
  rw [← tsum_geom_c hp, ← tsum_mul_left,
    ← ((summable_block hp hD).mul_left _).tsum_add (summable_geom_c hp _)]
  have : ∀ k : ℕ, (m : ℝ) * ((D k : ℝ) / (2 ^ p) ^ (k + 1)) + (c : ℝ) / (2 ^ p) ^ (k + 1) =
      h * (((2 : ℝ) ^ p - 1) / (2 ^ p) ^ (k + 1)) + (U k : ℝ) / (2 ^ p) ^ (k + 1) := fun k => by
    rw [← mul_div_assoc, ← add_div, hcast]; ring
  simp_rw [this]
  rw [((summable_geom_c hp _).mul_left _).tsum_add (summable_block hp hU), tsum_mul_left,
    tsum_geom_c hp, div_self (by linarith), mul_one]

theorem dg_natCast_add (h : ℕ) (w : ℝ) (n : ℕ) : dg ((h : ℝ) + w) n = dg w n := by
  unfold dg; rw [Int.fract_natCast_add]

/-! ## The witness and its streams -/

/-- `2^p - 1`. -/
def q (p : ℕ) : ℕ := 2 ^ p - 1

/-- The selector blocks. -/
noncomputable def D (W W' : ℕ) : ℕ → ℕ := sel IsPow2 W W'

/-- The witness. -/
noncomputable def x (p W W' : ℕ) : ℝ := blockReal p (D W W')

/-- The integer part of the block `m W + j q/15`. -/
def hpart (p m j W : ℕ) : ℕ := (m * W + j * (q p / 15)) / q p

/-- The fractional block of `m W + j q/15`. -/
def U (p m j W : ℕ) : ℕ := (m * W + j * (q p / 15)) % q p

/-- Ones of a `p`-bit block. -/
def pc (p W : ℕ) : ℕ := ∑ r ∈ Finset.range p, W / 2 ^ (p - 1 - r) % 2

/-- The per-block ones count of stream `(m, j)`. -/
def cnt (p W m j : ℕ) : ℕ := pc p (U p m j W)

/-- The eleven streams. -/
def streams : List (ℕ × ℕ) :=
  [(1, 0), (3, 0), (5, 0), (1, 1), (1, 2), (1, 4), (1, 8), (3, 1), (3, 2), (3, 4), (3, 8)]

/-- Both words fit, and every stream has a common integer part and a common block count. -/
def blockCheck (p W W' : ℕ) : Bool :=
  decide (W + 2 ≤ 2 ^ p) && decide (W' + 2 ≤ 2 ^ p) && streams.all fun s =>
    hpart p s.1 s.2 W == hpart p s.1 s.2 W' && cnt p W s.1 s.2 == cnt p W' s.1 s.2

section Generic

variable {p W W' : ℕ}

theorem hp1 (hp : 4 ≤ p) : 1 ≤ p := by omega

theorem q_dvd (h4 : 4 ∣ p) : q p / 15 * 15 = q p := by
  apply Nat.div_mul_cancel
  obtain ⟨k, rfl⟩ := h4
  unfold q
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow 16 1 k

theorem two_le (hp : 4 ≤ p) : 2 ≤ 2 ^ p :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hp)

theorem U_bound (hp : 4 ≤ p) (m j W : ℕ) : U p m j W + 2 ≤ 2 ^ p := by
  have h2 := two_le hp
  have : U p m j W < q p := Nat.mod_lt _ (by unfold q; omega)
  unfold q at this; omega

theorem D_mem (k : ℕ) : D W W' k = W ∨ D W W' k = W' := sel_cases _ _ _ k

theorem D_bound (hc : blockCheck p W W' = true) (k : ℕ) : D W W' k + 2 ≤ 2 ^ p := by
  unfold blockCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases D_mem (W := W) (W' := W') k with h | h <;> rw [h]
  exacts [hc.1.1, hc.1.2]

theorem stream_facts (hc : blockCheck p W W' = true) {m j : ℕ} (hs : (m, j) ∈ streams) :
    hpart p m j W = hpart p m j W' ∧ cnt p W m j = cnt p W' m j := by
  unfold blockCheck at hc
  simp only [Bool.and_eq_true] at hc
  have := List.all_eq_true.mp hc.2 _ hs
  simpa only [Bool.and_eq_true, beq_iff_eq] using this

theorem split (p m j V : ℕ) :
    m * V + j * (q p / 15) = hpart p m j V * (2 ^ p - 1) + U p m j V := by
  have := Nat.div_add_mod (m * V + j * (q p / 15)) (q p)
  unfold hpart U
  unfold q at *
  linarith [Nat.mul_comm (2 ^ p - 1) ((m * V + j * ((2 ^ p - 1) / 15)) / (2 ^ p - 1))]

theorem stream_eq (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {m j : ℕ}
    (hs : (m, j) ∈ streams) :
    stream m j (x p W W') = hpart p m j W + blockReal p (fun k => U p m j (D W W' k)) := by
  have hh := (stream_facts hc hs).1
  have h15 : (j : ℝ) / 15 = ((j * (q p / 15) : ℕ) : ℝ) / (2 ^ p - 1) := by
    have hq : ((q p : ℕ) : ℝ) = 2 ^ p - 1 := by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      unfold q; push_cast [this]; ring
    have h1 : ((q p / 15 : ℕ) : ℝ) * 15 = q p := by exact_mod_cast q_dvd h4
    have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by have := two_pow_gt_one (hp1 hp); linarith
    rw [← hq, eq_div_iff (by rw [hq]; exact hne), ← h1]
    push_cast; ring
  unfold stream x
  rw [h15]
  apply affine_blockReal (hp1 hp) (D_bound hc) (fun k => U_bound hp _ _ _)
  intro k
  rcases D_mem (W := W) (W' := W') k with h | h <;> rw [h]
  · exact split p m j W
  · rw [hh]; exact split p m j W'

theorem ones_blocks (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {m j : ℕ}
    (hs : (m, j) ∈ streams) (L : ℕ) :
    onesCount (stream m j (x p W W')) (p * L) = L * cnt p W m j := by
  have hcnt := (stream_facts hc hs).2
  have hz : (onesCount (stream m j (x p W W')) (p * L) : ℤ) =
      ∑ k ∈ Finset.range L, (pc p (U p m j (D W W' k)) : ℤ) := by
    rw [HexSixNine.onesCount_int, stream_eq hp h4 hc hs]
    simp only [dg_natCast_add]
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show p * (L + 1) = p * L + p by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      unfold pc
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [dg_blockReal (hp1 hp) (fun k => U_bound hp _ _ _) L r (Finset.mem_range.1 hr)]
  have hsum : ∑ k ∈ Finset.range L, (pc p (U p m j (D W W' k)) : ℤ) = L * cnt p W m j := by
    have hk : ∀ k, (pc p (U p m j (D W W' k)) : ℤ) = cnt p W m j := fun k => by
      rcases D_mem (W := W) (W' := W') k with h | h
      · rw [h]; rfl
      · rw [h, hcnt]; rfl
    rw [Finset.sum_congr rfl fun k _ => hk k]
    simp
  exact_mod_cast hz.trans hsum

/-! ## Exact balance per block -/

/-- Statistic `s` is exactly balanced over each block. -/
def Stat.exact (p W : ℕ) : Stat → Bool
  | .S1 => 2 * cnt p W 1 0 == p
  | .S3 => 2 * cnt p W 3 0 == p
  | .S5 => 2 * cnt p W 5 0 == p
  | .R1 => cnt p W 1 1 + cnt p W 1 2 + cnt p W 1 4 + cnt p W 1 8 == 2 * p
  | .R3 => cnt p W 3 1 + cnt p W 3 2 + cnt p W 3 4 + cnt p W 3 8 == 2 * p

/-- The block score: twice the ones minus the block length (summed for `R`). -/
def Stat.score (p W : ℕ) : Stat → ℤ
  | .S1 => 2 * (cnt p W 1 0 : ℤ) - p
  | .S3 => 2 * (cnt p W 3 0 : ℤ) - p
  | .S5 => 2 * (cnt p W 5 0 : ℤ) - p
  | .R1 => 2 * ((cnt p W 1 1 + cnt p W 1 2 + cnt p W 1 4 + cnt p W 1 8 : ℕ) : ℤ) - 4 * p
  | .R3 => 2 * ((cnt p W 3 1 + cnt p W 3 2 + cnt p W 3 4 + cnt p W 3 8 : ℕ) : ℤ) - 4 * p

theorem plain_holds (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {m : ℕ}
    (hs : (m, 0) ∈ streams) (he : 2 * cnt p W m 0 = p) (L : ℕ) :
    plainOk m (x p W W') (p * L) := by
  have hm : stream m 0 (x p W W') = (m : ℝ) * x p W W' := by simp [stream]
  have := ones_blocks hp h4 hc hs L
  rw [hm] at this
  have hr : (onesCount ((m : ℝ) * x p W W') (p * L) : ℝ) = ((p * L : ℕ) : ℝ) / 2 := by
    rw [this]; push_cast
    have : (p : ℝ) = 2 * cnt p W m 0 := by exact_mod_cast he.symm
    rw [this]; ring
  unfold plainOk
  rw [hr, sub_self, abs_zero]
  positivity

theorem rot_holds (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {m : ℕ}
    (hs1 : (m, 1) ∈ streams) (hs2 : (m, 2) ∈ streams) (hs4 : (m, 4) ∈ streams)
    (hs8 : (m, 8) ∈ streams)
    (he : cnt p W m 1 + cnt p W m 2 + cnt p W m 4 + cnt p W m 8 = 2 * p) (L : ℕ) :
    rotOk m (x p W W') (p * L) := by
  unfold rotOk
  rw [ones_blocks hp h4 hc hs1, ones_blocks hp h4 hc hs2, ones_blocks hp h4 hc hs4,
    ones_blocks hp h4 hc hs8]
  have : L * cnt p W m 1 + L * cnt p W m 2 + L * cnt p W m 4 + L * cnt p W m 8 =
      2 * (p * L) := by rw [← mul_add, ← mul_add, ← mul_add, he]; ring
  rw [this]; push_cast
  rw [sub_self, abs_zero]
  positivity

theorem holds_of_exact (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) (s : Stat)
    (he : s.exact p W = true) (L : ℕ) : s.holds (x p W W') (p * L) := by
  cases s <;> simp only [Stat.exact, beq_iff_eq] at he <;> unfold Stat.holds
  · exact plain_holds hp h4 hc (by decide) he L
  · exact plain_holds hp h4 hc (by decide) he L
  · exact plain_holds hp h4 hc (by decide) he L
  · exact rot_holds hp h4 hc (by decide) (by decide) (by decide) (by decide) he L
  · exact rot_holds hp h4 hc (by decide) (by decide) (by decide) (by decide) he L

/-! ## Missing triples -/

theorem dg_two {p : ℕ} (hp : 1 ≤ p) {D : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ p) (k s : ℕ)
    (hs : s < 2 * p) :
    dg (blockReal p D) (p * k + s) = (2 ^ p * D k + D (k + 1)) / 2 ^ (2 * p - 1 - s) % 2 := by
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hk1 : D (k + 1) < 2 ^ p := by have := hD (k + 1); omega
  rcases Nat.lt_or_ge s p with h | h
  · rw [dg_blockReal hp hD k s h]
    rw [show 2 * p - 1 - s = p + (p - 1 - s) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt hk1, add_zero]
  · rw [show p * k + s = p * (k + 1) + (s - p) by ring_nf; omega,
      dg_blockReal hp hD (k + 1) (s - p) (by omega)]
    set e := 2 * p - 1 - s
    have he : p - 1 - (s - p) = e := by omega
    rw [he, show 2 ^ p = 2 ^ e * 2 ^ (p - e) by rw [← pow_add]; congr 1; omega, mul_assoc,
      Nat.mul_add_div (Nat.two_pow_pos e), Nat.add_mod]
    have hev : 2 ^ (p - e) * D k % 2 = 0 := by
      rw [show p - e = (p - e - 1) + 1 by omega, pow_succ]
      simp [Nat.mul_mod, Nat.mul_comm]
    rw [hev, zero_add, Nat.mod_mod]

theorem tv_eq (Z e : ℕ) :
    4 * (Z / 2 ^ (e + 2) % 2) + 2 * (Z / 2 ^ (e + 1) % 2) + Z / 2 ^ e % 2 = Z / 2 ^ e % 8 := by
  rw [pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem tv_two {p : ℕ} (hp : 3 ≤ p) {D : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ p) (n : ℕ) :
    4 * dg (blockReal p D) n + 2 * dg (blockReal p D) (n + 1) + dg (blockReal p D) (n + 2) =
      (2 ^ p * D (n / p) + D (n / p + 1)) / 2 ^ (2 * p - 3 - n % p) % 8 := by
  have hr := Nat.mod_lt n (by omega : 0 < p)
  have hn : p * (n / p) + n % p = n := Nat.div_add_mod n p
  set k := n / p
  set r := n % p
  have h1 : 1 ≤ p := by omega
  rw [← hn, show p * k + r + 1 = p * k + (r + 1) by ring,
    show p * k + r + 2 = p * k + (r + 2) by ring,
    dg_two h1 hD k r (by omega), dg_two h1 hD k (r + 1) (by omega),
    dg_two h1 hD k (r + 2) (by omega)]
  have := tv_eq (2 ^ p * D k + D (k + 1)) (2 * p - 3 - r)
  rw [show 2 * p - 3 - r + 2 = 2 * p - 1 - r by omega,
    show 2 * p - 3 - r + 1 = 2 * p - 1 - (r + 1) by omega] at this
  rw [show 2 * p - 1 - (r + 2) = 2 * p - 3 - r by omega]
  exact this

/-- Kernel check: the plain stream `m x` misses triple value `t` over all block pairs. -/
def tripleMissing (p W W' m t : ℕ) : Bool :=
  (List.range p).all fun r => [W, W'].all fun V => [W, W'].all fun V' =>
    (2 ^ p * U p m 0 V + U p m 0 V') / 2 ^ (2 * p - 3 - r) % 8 != t

theorem missing (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {m t : ℕ}
    (hs : (m, 0) ∈ streams) (ht : t < 8) (h : tripleMissing p W W' m t = true) (n : ℕ) :
    ¬ OccursAt 2 (stream m 0 (x p W W')) (DepthOneKeys.word3 t) n := by
  intro hocc
  unfold DepthOneKeys.word3 at hocc
  rw [TripleCountFive.occursAt_triple_iff] at hocc
  obtain ⟨h1, h2, h3⟩ := hocc
  have hv := tv_two (by omega : 3 ≤ p) (D := fun k => U p m 0 (D W W' k))
    (fun k => U_bound hp _ _ _) n
  rw [stream_eq hp h4 hc hs] at h1 h2 h3
  rw [dg_natCast_add] at h1 h2 h3
  rw [h1, h2, h3] at hv
  have hmemW : ∀ k, D W W' k ∈ [W, W'] := fun k => by
    rcases D_mem (W := W) (W' := W') k with h | h <;> simp [h]
  have a1 := List.all_eq_true.mp h (n % p) (List.mem_range.2 (Nat.mod_lt _ (by omega)))
  have a2 := List.all_eq_true.mp a1 _ (hmemW (n / p))
  have a3 := List.all_eq_true.mp a2 _ (hmemW (n / p + 1))
  rw [← hv] at a3
  simp only [bne_iff_ne, ne_eq] at a3
  omega

theorem not_member (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) {t1 t3 t5 : ℕ}
    (ht : t1 < 8 ∧ t3 < 8 ∧ t5 < 8)
    (hm : (tripleMissing p W W' 1 t1 && tripleMissing p W W' 3 t3 &&
      tripleMissing p W W' 5 t5) = true) :
    ¬ Member (x p W W') := by
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨m1, m3⟩, m5⟩ := hm
  have e1 : stream 1 0 (x p W W') = x p W W' := by simp [stream]
  have e3 : stream 3 0 (x p W W') = 3 * x p W W' := by simp [stream]
  have e5 : stream 5 0 (x p W W') = 5 * x p W W' := by simp [stream]
  rintro (h | h | h)
  · obtain ⟨n, -, hn⟩ := h t1 ht.1 0
    rw [← e1] at hn
    exact missing hp h4 hc (by decide) ht.1 m1 n hn
  · obtain ⟨n, -, hn⟩ := h t3 ht.2.1 0
    rw [← e3] at hn
    exact missing hp h4 hc (by decide) ht.2.1 m3 n hn
  · obtain ⟨n, -, hn⟩ := h t5 ht.2.2 0
    rw [← e5] at hn
    exact missing hp h4 hc (by decide) ht.2.2 m5 n hn

/-- Every statistic except `d` is exactly balanced per block. -/
def allBut (p W : ℕ) (d : Stat) : Bool :=
  [Stat.S1, .S3, .S5, .R1, .R3].all fun s => s == d || s.exact p W

/-- **The generic witness.**  From the kernel checks, the four statistics other than `d` hold
at every multiple of `p`, and no trio member is fully recurrent. -/
theorem drop_of_checks (hp : 4 ≤ p) (h4 : 4 ∣ p) (hc : blockCheck p W W' = true) (d : Stat)
    (ha : allBut p W d = true) {t1 t3 t5 : ℕ} (ht : t1 < 8 ∧ t3 < 8 ∧ t5 < 8)
    (hm : (tripleMissing p W W' 1 t1 && tripleMissing p W W' 3 t3 &&
      tripleMissing p W W' 5 t5) = true) :
    (∀ L : ℕ, ∃ N ≥ L, ∀ s : Stat, s ≠ d → s.holds (x p W W') N) ∧ ¬ Member (x p W W') := by
  refine ⟨fun L => ⟨p * L, by nlinarith, fun s hs => holds_of_exact hp h4 hc s ?_ L⟩,
    not_member hp h4 hc ht hm⟩
  have := List.all_eq_true.mp ha s (by cases s <;> decide)
  simpa [beq_iff_eq, hs] using this

theorem irrational_of_ne (hp : 4 ≤ p) (hc : blockCheck p W W' = true) (hne : W ≠ W') :
    Irrational (x p W W') := by
  have h0 := D_bound hc 0
  have h1 := D_bound hc 1
  unfold blockCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact sel_irrational_p (hp1 hp) pow2_aperiodic hne hc.1.1 hc.1.2

end Generic

/-! ## Instances -/

/-- A drop witness for `d`: the other four statistics hold at arbitrarily large `N`, and no trio
member is fully recurrent. -/
def DropWitness (d : Stat) (y : ℝ) : Prop :=
  (∀ L : ℕ, ∃ N ≥ L, ∀ s : Stat, s ≠ d → s.holds y N) ∧ ¬ Member y

/-- The `R3` drop, irrational: `A = 1843`, `B = 6631`, blocks `AB` / `BA`.  `x` misses `010`,
`3x` misses `111`, `5x` misses `101`. -/
theorem drop_R3 : ∃ y : ℝ, Irrational y ∧ DropWitness .R3 y := by
  have hc : blockCheck 32 (1843 * 2 ^ 16 + 6631) (6631 * 2 ^ 16 + 1843) = true := by
    decide +kernel
  refine ⟨_, irrational_of_ne (by norm_num) hc (by norm_num),
    drop_of_checks (by norm_num) (by norm_num) hc .R3 (by decide +kernel)
      (t1 := 2) (t3 := 7) (t5 := 5) (by norm_num) (by decide +kernel)⟩

/-- The `R1` drop, irrational: `A = 11081`, `B = 11213`.  The trio misses `000`, `010`, `010`. -/
theorem drop_R1 : ∃ y : ℝ, Irrational y ∧ DropWitness .R1 y := by
  have hc : blockCheck 32 (11081 * 2 ^ 16 + 11213) (11213 * 2 ^ 16 + 11081) = true := by
    decide +kernel
  refine ⟨_, irrational_of_ne (by norm_num) hc (by norm_num),
    drop_of_checks (by norm_num) (by norm_num) hc .R1 (by decide +kernel)
      (t1 := 0) (t3 := 2) (t5 := 2) (by norm_num) (by decide +kernel)⟩

/-- The `S1` drop, irrational: `A = 28191`, `B = 28923`.  The trio misses `010`, `000`, `000`. -/
theorem drop_S1 : ∃ y : ℝ, Irrational y ∧ DropWitness .S1 y := by
  have hc : blockCheck 32 (28191 * 2 ^ 16 + 28923) (28923 * 2 ^ 16 + 28191) = true := by
    decide +kernel
  refine ⟨_, irrational_of_ne (by norm_num) hc (by norm_num),
    drop_of_checks (by norm_num) (by norm_num) hc .S1 (by decide +kernel)
      (t1 := 2) (t3 := 0) (t5 := 0) (by norm_num) (by decide +kernel)⟩

/-- The `S3` drop, irrational: a 4-bit word `12` and a 24-bit word `13781583`, as `AB` / `BA`
(`p = 28`).  The trio misses `000`, `000`, `010`. -/
theorem drop_S3 : ∃ y : ℝ, Irrational y ∧ DropWitness .S3 y := by
  have hc : blockCheck 28 (12 * 2 ^ 24 + 13781583) (13781583 * 2 ^ 4 + 12) = true := by
    decide +kernel
  refine ⟨_, irrational_of_ne (by norm_num) hc (by norm_num),
    drop_of_checks (by norm_num) (by norm_num) hc .S3 (by decide +kernel)
      (t1 := 0) (t3 := 0) (t5 := 2) (by norm_num) (by decide +kernel)⟩

/-- The `S5` drop, irrational: the 168-bit word `U` and its rotation by `96`.  The trio
misses `000`, `010`, `000`. -/
theorem drop_S5 : ∃ y : ℝ, Irrational y ∧ DropWitness .S5 y := by
  have hc : blockCheck 168 0x24bbbfd55555555557df7df5249249249249249249
      0x24924924924924924924bbbfd55555555557df7df5 = true := by
    decide +kernel
  refine ⟨_, irrational_of_ne (by norm_num) hc (by norm_num),
    drop_of_checks (by norm_num) (by norm_num) hc .S5 (by decide +kernel)
      (t1 := 0) (t3 := 2) (t5 := 0) (by norm_num) (by decide +kernel)⟩

/-- **Each of the five statistics of `member_of_rotated` is needed**, even for irrational `x`. -/
theorem each_needed (d : Stat) : ∃ y : ℝ, Irrational y ∧ DropWitness d y := by
  cases d
  exacts [drop_S1, drop_S3, drop_S5, drop_R1, drop_R3]

/-- The rational illustration: `x = 1/9 = 0.(000111)`, i.e. constant 12-bit blocks `455`. -/
theorem ninth_eq : x 12 455 455 = 1 / 9 := by
  have hD : D 455 455 = fun _ => 455 := by funext k; unfold D sel; split_ifs <;> rfl
  unfold x
  rw [hD, blockReal, tsum_geom_c (by norm_num)]
  norm_num

/-- **`x = 1/9` drops `R3`.**  `S1`, `S3`, `S5`, `R1` are exactly balanced over each 12-bit block;
`x` misses `010`, `3x = 1/3` misses `000`, `5x = 5/9` misses `010`. -/
theorem ninth : DropWitness .R3 (1 / 9) := by
  have hc : blockCheck 12 455 455 = true := by decide +kernel
  rw [← ninth_eq]
  exact drop_of_checks (by norm_num) (by norm_num) hc .R3 (by decide +kernel)
    (t1 := 2) (t3 := 0) (t5 := 2) (by norm_num) (by decide +kernel)

/-- The dropped statistic is far from balanced (kernel check of the block scores). -/
theorem teeth :
    Stat.score 32 (1843 * 2 ^ 16 + 6631) .R3 = 22 ∧
    Stat.score 32 (11081 * 2 ^ 16 + 11213) .R1 = 12 ∧
    Stat.score 32 (28191 * 2 ^ 16 + 28923) .S1 = 8 ∧
    Stat.score 28 (12 * 2 ^ 24 + 13781583) .S3 = 12 ∧
    Stat.score 168 0x24bbbfd55555555557df7df5249249249249249249 .S5 = 40 ∧
    Stat.score 12 455 .R3 = 12 := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.RotatedSharp
