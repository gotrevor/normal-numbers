/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveThirdsHeight
import NormalNumbers.SqrtTwoRoutes.PairHeightNorm
import NormalNumbers.SqrtTwoRoutes.PeriodicHeightNorm
import NormalNumbers.SqrtTwoRoutes.WindowedBlockCoupled

/-!
# The `{3, 5}` height coefficient is exactly `5`: a joint norm on the last two blocks

Read `FiveThirdsHeight.lean`, `PeriodicHeightNorm.lean` and `ThreeFiveHeightLower.lean`.

`FiveThirdsHeight.window_segments35` splits a window with no `11` in `3x` and `5x` into three
periodic blocks `[a, t₁)`, `[t₁, t₂)`, `[t₂, t₃)` of periods `≤ 3`.  Each gives a dyadic
approximant to `y = 21x`, since `2^p − 1 ∣ 21` (`WindowedBlock.periodicOn_approx_any`).  The
independent-block recurrence of `FiveThirdsHeight` costs `2^k L` per block.  Here only the first
block uses Liouville (`2^t₁ ≤ 168 K 4^a`).  The last two are one JOINT pair of nested dyadic
approximants, connecting integer `|d| ≤ 84`, and `PeriodicHeightNorm.three_blocks` bounds
`2^t₃ ≤ 199148544 A⁵ 2^(6a)`.

* `seg_shift`, `seg_uncons`, `seg_zero`: peel blocks off `Segments` (`G = 0`), restricted to start
  at the running cut (a `run` may start earlier, or end before the cut).
* `quad_lipM`: `|P(z)| ≤ (3 + M) K |z − y|` for `|z − y| ≤ M`.
* `approx_value`: an approximant `|y − P/2^s| < 42/2^t` has `|value P 2^s| ≤ 1890 K 4^s / 2^t`.
* `cut_of_segments`: three periodic blocks on `[s, e)` give `e ≤ 6s + 5L + 82` when `y` has
  coefficients `≤ K ≤ 2^L` (any menu whose certificate yields three blocks of periods `≤ 3`).
* `cut_bound`: for `{3, 5}`, a window legal on `[N, E)` has `E ≤ 6N + 5L + 109`.
* **`five_thirds_joint_window`**: a quadratic irrational `x` of height `H` has a `Hit35` in every
  `[N, 6N + 5 log₂ H + 160)`.
* **`five_thirds_uniform_joint`**: `HeightMenu.Uniform Hit35 6 5 145` (height of `3x`).
* **`five_thirds_exact`**: with `ThreeFiveHeightLower.obstruction`, the least `{3, 5}` height
  coefficient is exactly `5`, attained at slope `6`.

**Weight.**  Closes `FiveThirdsHeight.five_thirds_coefficient`'s interval `[5, 7]` to `5`, and
lowers the slope from `8` to `6`.  The ratio `5/3` costs height `5`, against `3` for the ratios
`3` and `11`.  The slope `6` is not known optimal.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveThirdsJoint

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight JointHeightNorm

/-! ## Peeling blocks off `Segments` -/

theorem seg_shift {D : ℕ → ℕ} {P r t a b : ℕ} (h : Segments D P 0 r t b) (ht : t ≤ a) :
    Segments D P 0 r a b := by
  cases h with
  | short hb => exact Segments.short (by omega)
  | run gap hp hP periodic rest => exact Segments.run (by omega) hp hP periodic rest

theorem seg_uncons {D : ℕ → ℕ} {P r a b : ℕ} (hP1 : 1 ≤ P) (h : Segments D P 0 (r+1) a b) :
    ∃ t p, a ≤ t ∧ 1 ≤ p ∧ p ≤ P ∧ PerSeq D p a t ∧ Segments D P 0 r t b := by
  cases h with
  | short hb =>
    exact ⟨a, 1, le_rfl, le_rfl, hP1, fun j h1 h2 => by omega, Segments.short (by omega)⟩
  | @run _ _ c t _ p gap hp hP periodic rest =>
    by_cases hat : a ≤ t
    · exact ⟨t, p, hat, hp, hP, fun j h1 h2 => periodic j (by omega) h2, rest⟩
    · exact ⟨a, p, le_rfl, hp, hP, fun j h1 h2 => by omega, seg_shift rest (by omega)⟩

theorem seg_zero {D : ℕ → ℕ} {P a b : ℕ} (h : Segments D P 0 0 a b) : b ≤ a := by
  cases h with
  | short hb => omega

/-! ## Approximants and values -/

/-- **Lipschitz bound at a root, at distance `≤ M`.** -/
theorem quad_lipM {y z A B C K M : ℝ} (root : A * y ^ 2 + B * y + C = 0)
    (hA : |A| ≤ K) (hB : |B| ≤ K) (hC : |C| ≤ K) (hz : |z - y| ≤ M) :
    |A * z ^ 2 + B * z + C| ≤ (3 + M) * K * |z - y| := by
  have K0 : 0 ≤ K := le_trans (abs_nonneg _) hA
  have fac : A * z ^ 2 + B * z + C = (z - y) * ((2 * A * y + B) + A * (z - y)) := by
    linear_combination root
  have disc : (2 * A * y + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * root
  have d9 : (2 * A * y + B) ^ 2 ≤ (3 * K) ^ 2 := by
    rw [disc]
    have h1 : B ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have h2 : -(4 * A * C) ≤ 4 * K ^ 2 := by
      have : |A * C| ≤ K * K := by rw [abs_mul]; exact mul_le_mul hA hC (abs_nonneg _) K0
      nlinarith [neg_abs_le (A * C)]
    nlinarith
  have t3 : |2 * A * y + B| ≤ 3 * K := by
    have := sq_le_sq.mp d9
    rwa [abs_of_nonneg (by linarith : 0 ≤ 3 * K)] at this
  have tA : |A * (z - y)| ≤ K * M := by
    rw [abs_mul]; exact mul_le_mul hA hz (abs_nonneg _) K0
  have big : |(2 * A * y + B) + A * (z - y)| ≤ (3 + M) * K := by
    calc _ ≤ |2 * A * y + B| + |A * (z - y)| := abs_add_le _ _
      _ ≤ 3 * K + K * M := add_le_add t3 tA
      _ = (3 + M) * K := by ring
  rw [fac, abs_mul, mul_comm ((3 + M) * K)]
  exact mul_le_mul_of_nonneg_left big (abs_nonneg _)

/-- **An approximant's value**: `|y − P/2^s| < 42/2^t` gives `|value P 2^s| ≤ 1890 K 4^s/2^t`. -/
theorem approx_value {y : ℝ} {a b c : ℤ} {K : ℝ} (root : (a : ℝ) * y ^ 2 + b * y + c = 0)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) {P : ℤ} {s t : ℕ}
    (hP : |y - P / 2 ^ s| < 42 / 2 ^ t) :
    |((value a b c P (2 ^ s) : ℤ) : ℝ)| * 2 ^ t ≤ 1890 * K * (2 ^ s) ^ 2 := by
  have K0 : 0 ≤ K := le_trans (abs_nonneg _) ha
  have qne : ((2 : ℤ) ^ s) ≠ 0 := by positivity
  have hz : |(P : ℝ) / 2 ^ s - y| ≤ 42 := by
    rw [abs_sub_comm]
    refine hP.le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 2)]
  have lip := quad_lipM root ha hb hc hz
  have hcast := PairHeightNorm.value_cast a b c P (2 ^ s) qne
  push_cast at hcast
  rw [hcast, abs_mul, abs_of_pos (by positivity)]
  have e1 : |(P : ℝ) / 2 ^ s - y| * 2 ^ t < 42 := by
    rw [abs_sub_comm]; rwa [lt_div_iff₀ (by positivity)] at hP
  calc ((2 : ℝ) ^ s) ^ 2 * |(a : ℝ) * ((P : ℝ) / 2 ^ s) ^ 2 + b * ((P : ℝ) / 2 ^ s) + c| * 2 ^ t
      ≤ ((2 : ℝ) ^ s) ^ 2 * ((3 + 42) * K * |(P : ℝ) / 2 ^ s - y|) * 2 ^ t := by gcongr
    _ = ((2 : ℝ) ^ s) ^ 2 * (45 * K) * (|(P : ℝ) / 2 ^ s - y| * 2 ^ t) := by ring
    _ ≤ ((2 : ℝ) ^ s) ^ 2 * (45 * K) * 42 := by gcongr
    _ = 1890 * K * ((2 : ℝ) ^ s) ^ 2 := by ring

/-! ## The joint window -/

/-- **Three blocks, joint bound**: if the digits of `x` on `[s, e)` split into three periodic
blocks of periods `≤ 3`, then `e ≤ 6s + 5L + 82`, when `y = 21x` is an irrational root of a
quadratic with coefficients `≤ K ≤ 2^L`. -/
theorem cut_of_segments {x : ℝ} {a b c : ℤ} {K : ℝ} {L : ℕ} (hy : Irrational (21 * x))
    (ha0 : a ≠ 0) (root : (a : ℝ) * (21 * x) ^ 2 + b * (21 * x) + c = 0) (hK : 1 ≤ K)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) (hKL : K ≤ 2 ^ L) {s e : ℕ}
    (seg : Segments (dig x) 3 0 3 s e) : e ≤ 6 * s + 5 * L + 82 := by
  obtain ⟨t1, p1, h01, p1a, p1b, per1, s1⟩ := seg_uncons (by norm_num) seg
  obtain ⟨t2, p2, h12, p2a, p2b, per2, s2⟩ := seg_uncons (by norm_num) s1
  obtain ⟨t3, p3, h23, p3a, p3b, per3, s3⟩ := seg_uncons (by norm_num) s2
  have hend := seg_zero s3
  obtain ⟨P1, hP1⟩ := WindowedBlock.periodicOn_approx_any p1a (by omega)
    (fun i h1 h2 => (per1 i h1 h2).symm)
  obtain ⟨P2, hP2⟩ := WindowedBlock.periodicOn_approx_any p2a (by omega)
    (fun i h1 h2 => (per2 i h1 h2).symm)
  obtain ⟨P3, hP3⟩ := WindowedBlock.periodicOn_approx_any p3a (by omega)
    (fun i h1 h2 => (per3 i h1 h2).symm)
  -- the first block: Liouville at scale `S = 2^(N+3)`
  have sep1 := HeightTrio.quad_sep hy ha0 root hK ha hb hc P1 (q := 2 ^ s) (by positivity)
  push_cast at sep1
  have first_real : (2 : ℝ) ^ t1 ≤ 168 * K * ((2 : ℝ) ^ s) ^ 2 := by
    have h := lt_of_le_of_lt sep1 hP1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    linarith
  -- the integer data
  set A : ℤ := 1890 * 2 ^ L with hAdef
  have hAr : 1890 * K ≤ (A : ℝ) := by rw [hAdef]; push_cast; linarith
  have hA0 : 0 < A := by positivity
  set q : ℤ := 2 ^ t1 with hq
  set R : ℤ := 2 ^ (t2 - t1) with hR
  set S : ℤ := 2 ^ s with hS
  set Ei : ℤ := 2 ^ t3 with hE
  set d : ℤ := P3 - R * P2 with hd
  have hqR : q * R = 2 ^ t2 := by rw [hq, hR, ← pow_add]; congr 1; omega
  have hRp : R * P2 + d = P3 := by rw [hd]; ring
  have q0 : 0 < q := by positivity
  have qne : q ≠ 0 := q0.ne'
  have l0 := PairHeightNorm.value_ne hy ha0 root P2 q qne
  have u0 : value a b c (R * P2 + d) (q * R) ≠ 0 := by
    rw [hRp, hqR]; exact PairHeightNorm.value_ne hy ha0 root P3 _ (by positivity)
  have left : |value a b c P2 q| * R ≤ A * q := by
    rw [hq, hR]
    have v := approx_value root ha hb hc hP2
    have key : ((|value a b c P2 (2 ^ t1)| * 2 ^ (t2 - t1) : ℤ) : ℝ) * (2 : ℝ) ^ t1 ≤
        ((A * 2 ^ t1 : ℤ) : ℝ) * 2 ^ t1 := by
      push_cast
      have e : (2 : ℝ) ^ (t2 - t1) * 2 ^ t1 = 2 ^ t2 := by rw [← pow_add]; congr 1; omega
      calc |((value a b c P2 (2 ^ t1) : ℤ) : ℝ)| * 2 ^ (t2 - t1) * 2 ^ t1
          = |((value a b c P2 (2 ^ t1) : ℤ) : ℝ)| * 2 ^ t2 := by rw [mul_assoc, e]
        _ ≤ 1890 * K * ((2 : ℝ) ^ t1) ^ 2 := v
        _ ≤ (A : ℝ) * 2 ^ t1 * 2 ^ t1 := by
          rw [sq, ← mul_assoc]; gcongr
    exact_mod_cast le_of_mul_le_mul_right key (by positivity)
  have right : Ei * |value a b c (R * P2 + d) (q * R)| ≤ A * (q * R) ^ 2 := by
    rw [hRp, hqR, hE]
    have v := approx_value root ha hb hc hP3
    have key : ((2 ^ t3 * |value a b c P3 (2 ^ t2)| : ℤ) : ℝ) ≤
        ((A * (2 ^ t2) ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [mul_comm]
      calc |((value a b c P3 (2 ^ t2) : ℤ) : ℝ)| * 2 ^ t3 ≤ 1890 * K * ((2 : ℝ) ^ t2) ^ 2 := v
        _ ≤ (A : ℝ) * ((2 : ℝ) ^ t2) ^ 2 := by gcongr
    exact_mod_cast key
  have dbound : |d| ≤ 84 := by
    have key : |(d : ℝ)| < 84 := by
      have e : (d : ℝ) =
          2 ^ t2 * (((P3 : ℝ) / 2 ^ t2 - 21 * x) + (21 * x - (P2 : ℝ) / 2 ^ t1)) := by
        rw [hd, hR]; push_cast
        have : (2 : ℝ) ^ t2 = 2 ^ (t2 - t1) * 2 ^ t1 := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      have h3 : |(P3 : ℝ) / 2 ^ t2 - 21 * x| < 42 / 2 ^ t3 := by rwa [abs_sub_comm]
      have h3' : (42 : ℝ) / 2 ^ t3 ≤ 42 / 2 ^ t2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) h23)
      have tri := abs_add_le ((P3 : ℝ) / 2 ^ t2 - 21 * x) (21 * x - (P2 : ℝ) / 2 ^ t1)
      have h84 : (84 : ℝ) / 2 ^ t2 = 42 / 2 ^ t2 + 42 / 2 ^ t2 := by ring
      have hsum : |((P3 : ℝ) / 2 ^ t2 - 21 * x) + (21 * x - (P2 : ℝ) / 2 ^ t1)| < 84 / 2 ^ t2 := by
        linarith [hP2]
      calc (2 : ℝ) ^ t2 * |((P3 : ℝ) / 2 ^ t2 - 21 * x) + (21 * x - (P2 : ℝ) / 2 ^ t1)|
          < 2 ^ t2 * (84 / 2 ^ t2) := by gcongr
        _ = 84 := by field_simp
    have : |d| < 84 := by exact_mod_cast key
    omega
  have first : q ≤ A * S ^ 2 := by
    have key : (q : ℝ) ≤ ((A * S ^ 2 : ℤ) : ℝ) := by
      rw [hq, hS]; push_cast
      calc (2 : ℝ) ^ t1 ≤ 168 * K * ((2 : ℝ) ^ s) ^ 2 := first_real
        _ ≤ (A : ℝ) * ((2 : ℝ) ^ s) ^ 2 := by gcongr; linarith
    exact_mod_cast key
  have nest : q ∣ R ∨ R ∣ q := by
    rcases le_total t1 (t2 - t1) with h | h
    · exact Or.inl (pow_dvd_pow 2 h)
    · exact Or.inr (pow_dvd_pow 2 h)
  have aA : |a| ≤ A := by
    have : ((|a| : ℤ) : ℝ) ≤ A := by push_cast; linarith
    exact_mod_cast this
  have tb := PeriodicHeightNorm.three_blocks q0 (by positivity) hA0 (by positivity) (by positivity)
    first nest aA dbound l0 u0 left right
  -- arithmetic: 2^t3 < 2^(6s + 5L + 83)
  have big : Ei < 2 ^ (6 * s + 5 * L + 83) := by
    calc Ei ≤ 199148544 * A ^ 5 * S ^ 6 := tb
      _ = 199148544 * 1890 ^ 5 * 2 ^ (5 * L + 6 * s) := by
        rw [hAdef, hS, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring_nf
      _ < 2 ^ 83 * 2 ^ (5 * L + 6 * s) := by gcongr; norm_num
      _ = 2 ^ (6 * s + 5 * L + 83) := by rw [← pow_add]; congr 1; omega
  have : t3 < 6 * s + 5 * L + 83 := by
    rw [hE] at big
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 big
  omega

/-- **The `{3, 5}` cut**: a window legal on `[N, E)` has `E ≤ 6N + 5L + 109`. -/
theorem cut_bound {x : ℝ} {a b c : ℤ} {K : ℝ} {L : ℕ} (hy : Irrational (21 * x)) (ha0 : a ≠ 0)
    (root : (a : ℝ) * (21 * x) ^ 2 + b * (21 * x) + c = 0) (hK : 1 ≤ K)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) (hKL : K ≤ 2 ^ L) {N E : ℕ}
    (legal : ∀ j, N ≤ j → j < E → LegalP 3 5 x j) : E ≤ 6 * N + 5 * L + 109 := by
  have := cut_of_segments hy ha0 root hK ha hb hc hKL (window_segments35 x N E legal)
  omega

theorem irr21 {x : ℝ} {k : ℚ} (hk : k ≠ 0) (h : Irrational ((k : ℝ) * x)) (c : ℚ)
    (hc : (c : ℝ) = 21 / k) : Irrational (21 * x) := by
  rintro ⟨r, hr⟩
  apply h
  refine ⟨r / c, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  push_cast
  rw [hr, hc]
  field_simp

/-- **The `{3, 5}` joint height window**: `[N, 6N + 5 log₂ H + 160)`. -/
theorem five_thirds_joint_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 6 * N + 5 * Nat.log 2 H + 160 ∧ Hit35 x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hy : Irrational (21 * x) := irr21 (k := 1) one_ne_zero (by simpa using hx) 21 (by norm_num)
  have root' : ((a : ℤ) : ℝ) * (21 * x) ^ 2 + ((21 * b : ℤ) : ℝ) * (21 * x) +
      ((441 * c : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination 441 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have hKL : (441 : ℝ) * H ≤ 2 ^ (Nat.log 2 H + 10) := by
    have : (2 : ℝ) ^ (Nat.log 2 H + 10) = 2 ^ (Nat.log 2 H + 1) * 512 := by
      rw [show Nat.log 2 H + 10 = (Nat.log 2 H + 1) + 9 by ring, pow_add]; norm_num
    rw [this]; nlinarith
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 6 * N + 5 * (Nat.log 2 H + 10) + 110 → LegalP 3 5 x j := by
    intro j h1 h2
    have hj := hn j h1 (by omega)
    unfold Hit35 at hj
    push Not at hj
    have g1 : ¬(dg (3*x) j = 1 ∧ dg (3*x) (j+1) = 1) := fun H =>
      hj.1 ((occursAt_pair_iff _ _ _ _).2 H)
    have g2 : ¬(dg (5*x) j = 1 ∧ dg (5*x) (j+1) = 1) := fun H =>
      hj.2 ((occursAt_pair_iff _ _ _ _).2 H)
    refine ⟨?_, ?_⟩
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2
  have := cut_bound (K := 441 * H) hy ha0 root' (by linarith) (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) hKL legal
  omega

/-- **Uniform form** (height of `3x`). -/
theorem five_thirds_uniform_joint : HeightMenu.Uniform Hit35 6 5 145 := by
  intro x a b c H hy3 ha0 root hH1 ha hb hc N
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hy : Irrational (21 * x) := irr21 (k := 3) (by norm_num) (by simpa using hy3) 7
    (by norm_num)
  have root' : ((a : ℤ) : ℝ) * (21 * x) ^ 2 + ((7 * b : ℤ) : ℝ) * (21 * x) +
      ((49 * c : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination 49 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have hKL : (49 : ℝ) * H ≤ 2 ^ (Nat.log 2 H + 7) := by
    have : (2 : ℝ) ^ (Nat.log 2 H + 7) = 2 ^ (Nat.log 2 H + 1) * 64 := by
      rw [show Nat.log 2 H + 7 = (Nat.log 2 H + 1) + 6 by ring, pow_add]; norm_num
    rw [this]; nlinarith
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 6 * N + 5 * (Nat.log 2 H + 7) + 110 → LegalP 3 5 x j := by
    intro j h1 h2
    have hj := hn j h1 (by exact_mod_cast (show j < 6 * N + 5 * Nat.log 2 H + 145 by omega))
    unfold Hit35 at hj
    push Not at hj
    have g1 : ¬(dg (3*x) j = 1 ∧ dg (3*x) (j+1) = 1) := fun H =>
      hj.1 ((occursAt_pair_iff _ _ _ _).2 H)
    have g2 : ¬(dg (5*x) j = 1 ∧ dg (5*x) (j+1) = 1) := fun H =>
      hj.2 ((occursAt_pair_iff _ _ _ _).2 H)
    refine ⟨?_, ?_⟩
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2
  have := cut_bound (K := 49 * H) hy ha0 root' (by linarith) (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) hKL legal
  omega

/-- **The `{3, 5}` height coefficient is exactly `5`**, attained at slope `6`. -/
theorem five_thirds_exact :
    HeightMenu.Uniform Hit35 6 5 145 ∧ ∀ α β γ : ℝ, HeightMenu.Uniform Hit35 α β γ → 5 ≤ β := by
  refine ⟨five_thirds_uniform_joint, fun α β γ h => ?_⟩
  by_contra! hb
  exact ThreeFiveHeightLower.obstruction hb h

end NormalNumbers.SqrtTwoRoutes.FiveThirdsJoint
