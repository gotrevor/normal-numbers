/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleUpper
import NormalNumbers.SqrtTwoRoutes.FiveThirdsJoint
import NormalNumbers.SqrtTwoRoutes.PeriodicHeightNormD

/-!
# Joint norms for the menu `{43, 55, 67}`

Read `FiveCycleUpper.lean`, `FiveThirdsJoint.lean` and `PeriodicHeightNormD.lean`.

* `M = lcm (2^p − 1, p ≤ 13)`; `approxM`: every periodic block of period `≤ 13` gives a dyadic
  approximant of `M x` (short blocks by the floor), so all five blocks of
  `FiveCycleSegments.window_segments` approximate one number.
* `seg_unconsG`: peel a block after a gap `≤ G` (always five blocks, possibly empty).
* `pair_data`: two consecutive blocks with gap `≤ 55` give the nested data of
  `PeriodicHeightNormD.two_blocksD` / `three_blocksD` (connecting integer `|d| ≤ 4M 2^55`).
* **`cut5`**: five blocks on `[s, e)` and `M x` an irrational quadratic root with coefficients
  `≤ K ≤ 2^L` force `e ≤ 18s + 17L + 5841`: Liouville on block 1, `three_blocksD` on blocks
  `(1; 2, 3)`, `two_blocksD` on `(4, 5)`.
* **`height_window_joint`**: a quadratic irrational `x` of height `H` has a hit in every
  `[N, 18N + 17 log₂ H + 8030)`.
* **`uniform_joint`**: `HeightMenu.Uniform FiveCycleUpper.HitM 18 17 7979`.
* **`coefficient_joint`**: with `FiveCycleBaselineLower.obstruction`, the least height coefficient
  of the menu lies in `[5, 17]` (was `[5, 31]` in `FiveCycleUpper`).

**Weight.**  Halves the slope (`32 → 18`) and nearly halves the coefficient (`31 → 17`) by
pairing blocks: blocks `1, 2, 3` jointly give `t₃ ≤ 6c₁`, the pair `(4, 5)` gives
`t₅ ≤ 3t₃`.  Reaching `9`, the `2r − 1`
pattern of `FiveThirdsJoint` and `FourStageSeven`, would need three or four nested approximants
jointly; pairs alone stop at `17`.  No statement about `√2` at its fixed height.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleJoint
open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight JointHeightNorm FiveThirdsJoint

/-- The common dyadic multiplier: `lcm (2^p − 1)` over every period `1 .. 13` (the `Segments`
type records only `p ≤ 13`; the actual periods `1, 2, 4, 13` would need `122865`). -/
def M : ℕ := 3690103574091339405

/-- **Every block approximates `M x`**: periods `1, 2, 4, 13`, short blocks by the floor. -/
theorem approxM {x : ℝ} {p a b : ℕ} (p1 : 1 ≤ p) (p13 : p ≤ 13)
    (per : WindowedBlock.PeriodicOn x p a b) :
    ∃ P : ℤ, |(M : ℝ) * x - P / 2 ^ a| < 2 * M / 2 ^ b := by
  by_cases hlen : a + p ≤ b
  · obtain ⟨P, hP⟩ := WindowedBlock.periodicOn_approx hlen per
    obtain ⟨t, ht, htpos, htle⟩ : ∃ t : ℕ, (t : ℝ) * (2 ^ p - 1) = M ∧ 0 < t ∧
        t * 2 ^ p ≤ 2 * M := by
      interval_cases p
      · exact ⟨3690103574091339405, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨1230034524697113135, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨527157653441619915, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨246006904939422627, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨119035599164236755, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨58573072604624435, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨29055933654262515, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨14470994408201331, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨7221337718378355, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨3607139368613235, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨1802688604832115, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨901124193917299, by norm_num [M], by decide, by norm_num [M]⟩
      · exact ⟨450507089987955, by norm_num [M], by decide, by norm_num [M]⟩
    refine ⟨t * P, ?_⟩
    have hx : (M : ℝ) * x - ((↑t * P : ℤ) : ℝ) / 2 ^ a =
        (t : ℝ) * ((2 ^ p - 1) * x - P / 2 ^ a) := by push_cast; rw [← ht]; ring
    rw [hx, abs_mul, abs_of_pos (by exact_mod_cast htpos : (0:ℝ) < t)]
    have hb : (2 : ℝ) ^ b = 2 ^ (b - p) * 2 ^ p := by rw [← pow_add]; congr 1; omega
    calc (t:ℝ) * |((2:ℝ) ^ p - 1) * x - P / 2 ^ a| < t * (1 / 2 ^ (b - p)) :=
          mul_lt_mul_of_pos_left hP (by exact_mod_cast htpos)
      _ ≤ 2 * M / 2 ^ b := by
          rw [hb]
          have ht' : (t:ℝ) * 2 ^ p ≤ 2 * M := by exact_mod_cast htle
          field_simp
          nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (2:ℝ) ^ (b - p) by positivity)]
  · refine ⟨⌊(M : ℝ) * x * 2 ^ a⌋, ?_⟩
    have hQ : (0:ℝ) < 2 ^ a := by positivity
    have hb : (2:ℝ) ^ b < 2 * M * 2 ^ a := by
      have : (2:ℝ) ^ b ≤ 2 ^ (a + 13) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at this
      have : (2:ℝ) ^ 13 < 2 * M := by norm_num [M]
      nlinarith
    have h1 := Int.floor_le ((M : ℝ) * x * 2 ^ a)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * x * 2 ^ a)
    have e : (M : ℝ) * x - (⌊(M : ℝ) * x * 2 ^ a⌋ : ℝ) / 2 ^ a =
        ((M : ℝ) * x * 2 ^ a - ⌊(M : ℝ) * x * 2 ^ a⌋) / 2 ^ a := by field_simp
    rw [e, abs_div, abs_of_pos hQ, abs_of_nonneg (by linarith),
      div_lt_div_iff₀ hQ (by positivity)]
    have hf : (M : ℝ) * x * 2 ^ a - ⌊(M : ℝ) * x * 2 ^ a⌋ < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hf (show (0:ℝ) < 2 ^ b by positivity)]

/-- **An approximant's value**: `|y − P/2^s| < 2M/2^t` gives
`|value P 2^s| 2^t ≤ (3 + 2M) 2M K 4^s`. -/
theorem valueM {y : ℝ} {a b c : ℤ} {K : ℝ} (root : (a : ℝ) * y ^ 2 + b * y + c = 0)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) {P : ℤ} {s t : ℕ}
    (hP : |y - P / 2 ^ s| < 2 * M / 2 ^ t) :
    |((value a b c P (2 ^ s) : ℤ) : ℝ)| * 2 ^ t ≤ (3 + 2 * M) * (2 * M) * K * (2 ^ s) ^ 2 := by
  have K0 : 0 ≤ K := le_trans (abs_nonneg _) ha
  have qne : ((2 : ℤ) ^ s) ≠ 0 := by positivity
  have hz : |(P : ℝ) / 2 ^ s - y| ≤ 2 * M := by
    rw [abs_sub_comm]
    refine hP.le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 2), show (0:ℝ) ≤ M by positivity]
  have lip := quad_lipM root ha hb hc hz
  have hcast := PairHeightNorm.value_cast a b c P (2 ^ s) qne
  push_cast at hcast
  rw [hcast, abs_mul, abs_of_pos (by positivity)]
  have e1 : |(P : ℝ) / 2 ^ s - y| * 2 ^ t < 2 * M := by
    rw [abs_sub_comm]; rwa [lt_div_iff₀ (by positivity)] at hP
  calc ((2 : ℝ) ^ s) ^ 2 * |(a : ℝ) * ((P : ℝ) / 2 ^ s) ^ 2 + b * ((P : ℝ) / 2 ^ s) + c| * 2 ^ t
      ≤ ((2 : ℝ) ^ s) ^ 2 * ((3 + 2 * M) * K * |(P : ℝ) / 2 ^ s - y|) * 2 ^ t := by gcongr
    _ = ((2 : ℝ) ^ s) ^ 2 * ((3 + 2 * M) * K) * (|(P : ℝ) / 2 ^ s - y| * 2 ^ t) := by ring
    _ ≤ ((2 : ℝ) ^ s) ^ 2 * ((3 + 2 * M) * K) * (2 * M) := by gcongr
    _ = (3 + 2 * M) * (2 * M) * K * ((2 : ℝ) ^ s) ^ 2 := by ring

/-! ## Peeling blocks with gaps -/

theorem seg_shiftG {D : ℕ → ℕ} {P G r t a b : ℕ} (h : Segments D P G r t b) (ht : t ≤ a) :
    Segments D P G r a b := by
  cases h with
  | short hb => exact Segments.short (by omega)
  | run gap hp hP periodic rest => exact Segments.run (by omega) hp hP periodic rest

/-- One block after a gap `≤ G`, always present (possibly empty). -/
theorem seg_unconsG {D : ℕ → ℕ} {P G r a b : ℕ} (hP1 : 1 ≤ P)
    (h : Segments D P G (r+1) a b) :
    ∃ c t p, a ≤ c ∧ c ≤ a + G ∧ c ≤ t ∧ 1 ≤ p ∧ p ≤ P ∧ PerSeq D p c t ∧
      Segments D P G r t b := by
  cases h with
  | short hb =>
    exact ⟨a, a, 1, le_rfl, by omega, le_rfl, le_rfl, hP1, fun j h1 h2 => by omega,
      Segments.short (by omega)⟩
  | @run _ _ c t _ p gap hp hP periodic rest =>
    by_cases hct : max a c ≤ t
    · exact ⟨max a c, t, p, le_max_left _ _, by omega, hct, hp, hP,
        fun j h1 h2 => periodic j (by omega) h2, rest⟩
    · exact ⟨max a c, max a c, p, le_max_left _ _, by omega, le_rfl, hp, hP,
        fun j h1 h2 => by omega, seg_shiftG rest (by omega)⟩

theorem seg_zeroG {D : ℕ → ℕ} {P G a b : ℕ} (h : Segments D P G 0 a b) : b ≤ a + G := by
  cases h with
  | short hb => exact hb

/-! ## Five blocks: Liouville, then two joint pairs -/

theorem pow_two_le {t X : ℕ} (h : (2 : ℤ) ^ t ≤ 2 ^ X) : t ≤ X :=
  (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h

/-- The joint data of two consecutive blocks `[c, t)`, `[c', t')` with `t ≤ c' ≤ t + 55`. -/
theorem pair_data {y : ℝ} {a b c : ℤ} {K : ℝ} {L : ℕ} (hy : Irrational y) (ha0 : a ≠ 0)
    (root : (a : ℝ) * y ^ 2 + b * y + c = 0) (hK : 1 ≤ K)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) (hKL : K ≤ 2 ^ L)
    {c2 t2 c3 t3 : ℕ} {P2 P3 : ℤ} (h22 : c2 ≤ t2) (h23 : t2 ≤ c3) (g3 : c3 ≤ t2 + 55)
    (h33 : c3 ≤ t3)
    (hP2 : |y - P2 / 2 ^ c2| < 2 * M / 2 ^ t2) (hP3 : |y - P3 / 2 ^ c3| < 2 * M / 2 ^ t3) :
    let A : ℤ := (3 + 2 * M) * (2 * M) * 2 ^ 55 * 2 ^ L
    let q : ℤ := 2 ^ c2
    let R : ℤ := 2 ^ (c3 - c2)
    let d : ℤ := P3 - R * P2
    0 < q ∧ 0 < R ∧ 0 < A ∧ (q ∣ R ∨ R ∣ q) ∧ |a| ≤ A ∧ |d| ≤ 4 * M * 2 ^ 55 ∧
      value a b c P2 q ≠ 0 ∧ value a b c (R * P2 + d) (q * R) ≠ 0 ∧
      |value a b c P2 q| * R ≤ A * q ∧
      2 ^ t3 * |value a b c (R * P2 + d) (q * R)| ≤ A * (q * R) ^ 2 := by
  intro A q R d
  have hqR : q * R = 2 ^ c3 := by
    simp only [q, R]; rw [← pow_add]; congr 1; omega
  have hRp : R * P2 + d = P3 := by simp only [d]; ring
  have q0 : 0 < q := by positivity
  have M0 : (0 : ℤ) < M := by norm_num [M]
  have A0 : 0 < A := by
    simp only [A]
    exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by positivity)) (by positivity)
  have Ar : (3 + 2 * (M : ℝ)) * (2 * M) * K * 2 ^ 55 ≤ (A : ℝ) := by
    simp only [A]; push_cast
    have : (0 : ℝ) ≤ (3 + 2 * M) * (2 * M) * 2 ^ 55 := by positivity
    nlinarith
  have C1 : (1 : ℝ) ≤ (3 + 2 * (M : ℝ)) * (2 * M) * 2 ^ 55 := by norm_num [M]
  refine ⟨q0, by positivity, A0, ?_, ?_, ?_, PairHeightNorm.value_ne hy ha0 root P2 q q0.ne',
    by rw [hRp, hqR]; exact PairHeightNorm.value_ne hy ha0 root P3 _ (by positivity), ?_, ?_⟩
  · rcases le_total c2 (c3 - c2) with h | h
    · exact Or.inl (pow_dvd_pow 2 h)
    · exact Or.inr (pow_dvd_pow 2 h)
  · have : ((|a| : ℤ) : ℝ) ≤ A := by
      push_cast
      have : K ≤ (3 + 2 * (M : ℝ)) * (2 * M) * K * 2 ^ 55 := by nlinarith
      linarith
    exact_mod_cast this
  · have key : |(d : ℝ)| < 4 * M * 2 ^ 55 := by
      have e : (d : ℝ) = 2 ^ c3 * (((P3 : ℝ) / 2 ^ c3 - y) + (y - (P2 : ℝ) / 2 ^ c2)) := by
        simp only [d, R]; push_cast
        have : (2 : ℝ) ^ c3 = 2 ^ (c3 - c2) * 2 ^ c2 := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      have h3 : |(P3 : ℝ) / 2 ^ c3 - y| < 2 * M / 2 ^ t2 := by
        rw [abs_sub_comm]
        exact hP3.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      have h2 : |y - (P2 : ℝ) / 2 ^ c2| < 2 * M / 2 ^ t2 := hP2
      have hsum : |((P3 : ℝ) / 2 ^ c3 - y) + (y - (P2 : ℝ) / 2 ^ c2)| < 4 * M / 2 ^ t2 := by
        have tri := abs_add_le ((P3 : ℝ) / 2 ^ c3 - y) (y - (P2 : ℝ) / 2 ^ c2)
        have : (4 : ℝ) * M / 2 ^ t2 = 2 * M / 2 ^ t2 + 2 * M / 2 ^ t2 := by ring
        linarith
      have sc : (2 : ℝ) ^ c3 ≤ 2 ^ 55 * 2 ^ t2 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ c3 * |((P3 : ℝ) / 2 ^ c3 - y) + (y - (P2 : ℝ) / 2 ^ c2)|
          ≤ 2 ^ 55 * 2 ^ t2 * |((P3 : ℝ) / 2 ^ c3 - y) + (y - (P2 : ℝ) / 2 ^ c2)| := by gcongr
        _ < 2 ^ 55 * 2 ^ t2 * (4 * M / 2 ^ t2) := by gcongr
        _ = 4 * M * 2 ^ 55 := by field_simp
    have : |(d : ℝ)| < ((4 * M * 2 ^ 55 : ℤ) : ℝ) := by push_cast; norm_num at key ⊢; linarith
    exact le_of_lt (by exact_mod_cast this)
  · have v := valueM root ha hb hc hP2
    have key : ((|value a b c P2 q| * R : ℤ) : ℝ) * 2 ^ t2 ≤ ((A * q : ℤ) : ℝ) * 2 ^ t2 := by
      simp only [q, R]; push_cast
      have sc : (2 : ℝ) ^ (c3 - c2) ≤ 2 ^ 55 * 2 ^ t2 / 2 ^ c2 := by
        rw [le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have vnn : (0 : ℝ) ≤ |((value a b c P2 (2 ^ c2) : ℤ) : ℝ)| := abs_nonneg _
      calc |((value a b c P2 (2 ^ c2) : ℤ) : ℝ)| * 2 ^ (c3 - c2) * 2 ^ t2
          ≤ |((value a b c P2 (2 ^ c2) : ℤ) : ℝ)| * (2 ^ 55 * 2 ^ t2 / 2 ^ c2) * 2 ^ t2 := by
            gcongr
        _ = (|((value a b c P2 (2 ^ c2) : ℤ) : ℝ)| * 2 ^ t2) * 2 ^ 55 * (2 ^ t2 / 2 ^ c2) := by
            ring
        _ ≤ ((3 + 2 * M) * (2 * M) * K * ((2 : ℝ) ^ c2) ^ 2) * 2 ^ 55 * (2 ^ t2 / 2 ^ c2) := by
            gcongr
        _ = ((3 + 2 * M) * (2 * M) * K * 2 ^ 55) * 2 ^ c2 * 2 ^ t2 := by
            field_simp
        _ ≤ (A : ℝ) * 2 ^ c2 * 2 ^ t2 := by gcongr
    exact_mod_cast le_of_mul_le_mul_right key (by positivity)
  · rw [hRp, hqR]
    have v := valueM root ha hb hc hP3
    have key : ((2 ^ t3 * |value a b c P3 (2 ^ c3)| : ℤ) : ℝ) ≤
        ((A * (2 ^ c3) ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [mul_comm]
      calc |((value a b c P3 (2 ^ c3) : ℤ) : ℝ)| * 2 ^ t3
          ≤ (3 + 2 * M) * (2 * M) * K * ((2 : ℝ) ^ c3) ^ 2 := v
        _ ≤ (A : ℝ) * ((2 : ℝ) ^ c3) ^ 2 := by
            gcongr
            have : (3 + 2 * (M : ℝ)) * (2 * M) * K ≤ (3 + 2 * M) * (2 * M) * K * 2 ^ 55 := by
              have : (0 : ℝ) ≤ (3 + 2 * M) * (2 * M) * K := by
                have : (0:ℝ) ≤ K := by linarith
                positivity
              nlinarith
            linarith
    exact_mod_cast key

theorem A_le (L : ℕ) : (3 + 2 * (M : ℤ)) * (2 * M) * 2 ^ 55 * 2 ^ L ≤ 2 ^ (181 + L) := by
  have c : (3 + 2 * (M : ℤ)) * (2 * M) * 2 ^ 55 ≤ 2 ^ 181 := by norm_num [M]
  calc (3 + 2 * (M : ℤ)) * (2 * M) * 2 ^ 55 * 2 ^ L ≤ 2 ^ 181 * 2 ^ L := by gcongr
    _ = 2 ^ (181 + L) := by rw [pow_add]

theorem D_le : (4 * (M : ℤ) * 2 ^ 55) ≤ 2 ^ 119 := by norm_num [M]

theorem D_facts : (1 : ℤ) ≤ 4 * M * 2 ^ 55 ∧ 2 * (4 * (M : ℤ) * 2 ^ 55) ≤ 2 ^ 120 ∧
    (2 * (4 * (M : ℤ) * 2 ^ 55) ^ 2) ^ 2 ≤ 2 ^ 478 := by
  have h := D_le
  have h0 : (0 : ℤ) ≤ 4 * M * 2 ^ 55 := by positivity
  refine ⟨by norm_num [M], ?_, ?_⟩
  · calc 2 * (4 * (M : ℤ) * 2 ^ 55) ≤ 2 * 2 ^ 119 := by gcongr
      _ = 2 ^ 120 := by norm_num
  · calc (2 * (4 * (M : ℤ) * 2 ^ 55) ^ 2) ^ 2 ≤ (2 * (2 ^ 119) ^ 2) ^ 2 := by gcongr
      _ = 2 ^ 478 := by rw [← pow_mul, ← pow_succ', ← pow_mul]

/-- Exponent form of `three_blocksD` at the five-block constants. -/
theorem three_exp {t3 c1 L : ℕ} {A D : ℤ} (A0 : 0 < A) (hA : A ≤ 2 ^ (181 + L))
    (hD4 : (2 * D ^ 2) ^ 2 ≤ 2 ^ 478)
    (h : (2 : ℤ) ^ t3 ≤ (2 * D ^ 2) ^ 2 * A ^ 5 * (2 ^ c1) ^ 6) :
    t3 ≤ 1383 + 5 * L + 6 * c1 := by
  apply pow_two_le
  calc (2 : ℤ) ^ t3 ≤ _ := h
    _ ≤ 2 ^ 478 * (2 ^ (181 + L)) ^ 5 * (2 ^ c1) ^ 6 := by
        have : A ^ 5 ≤ (2 ^ (181 + L)) ^ 5 := pow_le_pow_left₀ A0.le hA 5
        have p6 : (0 : ℤ) ≤ (2 ^ c1) ^ 6 := by positivity
        have a5 : (0 : ℤ) ≤ A ^ 5 := by positivity
        have : (2 * D ^ 2) ^ 2 * A ^ 5 ≤ 2 ^ 478 * (2 ^ (181 + L)) ^ 5 :=
          mul_le_mul hD4 this a5 (by positivity)
        exact mul_le_mul_of_nonneg_right this p6
    _ = 2 ^ (1383 + 5 * L + 6 * c1) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

/-- Exponent form of `two_blocksD` at the five-block constants. -/
theorem two_exp {t5 t3 L : ℕ} {A D q : ℤ} (A0 : 0 < A) (hA : A ≤ 2 ^ (181 + L))
    (hD2 : 2 * D ≤ 2 ^ 120) (hD4 : (2 * D ^ 2) ^ 2 ≤ 2 ^ 478) (q0 : 0 < q)
    (hq : q ≤ 2 ^ (t3 + 55))
    (h : (2 : ℤ) ^ t5 ≤ max (2 * D * A ^ 2 * q ^ 3) ((2 * D ^ 2) ^ 2 * A ^ 3 * q ^ 2)) :
    t5 ≤ max (647 + 2 * L + 3 * t3) (1131 + 3 * L + 2 * t3) := by
  apply pow_two_le
  have b1 : 2 * D * A ^ 2 * q ^ 3 ≤ 2 ^ (647 + 2 * L + 3 * t3) := by
    have e : (2 : ℤ) ^ (647 + 2 * L + 3 * t3) =
        2 ^ 120 * (2 ^ (181 + L)) ^ 2 * (2 ^ (t3 + 55)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e]
    have x1 : A ^ 2 ≤ (2 ^ (181 + L)) ^ 2 := pow_le_pow_left₀ A0.le hA 2
    have x2 : q ^ 3 ≤ (2 ^ (t3 + 55)) ^ 3 := pow_le_pow_left₀ q0.le hq 3
    have y1 : 2 * D * A ^ 2 ≤ 2 ^ 120 * (2 ^ (181 + L)) ^ 2 :=
      mul_le_mul hD2 x1 (by positivity) (by positivity)
    exact mul_le_mul y1 x2 (by positivity) (by positivity)
  have b2 : (2 * D ^ 2) ^ 2 * A ^ 3 * q ^ 2 ≤ 2 ^ (1131 + 3 * L + 2 * t3) := by
    have e : (2 : ℤ) ^ (1131 + 3 * L + 2 * t3) =
        2 ^ 478 * (2 ^ (181 + L)) ^ 3 * (2 ^ (t3 + 55)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e]
    have x1 : A ^ 3 ≤ (2 ^ (181 + L)) ^ 3 := pow_le_pow_left₀ A0.le hA 3
    have x2 : q ^ 2 ≤ (2 ^ (t3 + 55)) ^ 2 := pow_le_pow_left₀ q0.le hq 2
    have y1 : (2 * D ^ 2) ^ 2 * A ^ 3 ≤ 2 ^ 478 * (2 ^ (181 + L)) ^ 3 :=
      mul_le_mul hD4 x1 (by positivity) (by positivity)
    exact mul_le_mul y1 x2 (by positivity) (by positivity)
  calc (2 : ℤ) ^ t5 ≤ _ := h
    _ ≤ max (2 ^ (647 + 2 * L + 3 * t3)) (2 ^ (1131 + 3 * L + 2 * t3)) := max_le_max b1 b2
    _ ≤ _ := max_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
        (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))

-- v4.36 port: `Real` arithmetic is no longer irreducible here; checks through the literal `M`
-- recurse deeper, and the `constructorNameAsVariable` linter recurses through them.
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
/-- **Five blocks, two joint pairs**: if the digits of `x` on `[s, e)` split into five periodic
blocks of period `≤ 13` with gaps `≤ 55`, then `e ≤ 18s + 17L + 5841`, when `y = M x` is an
irrational root of a quadratic with coefficients `≤ K ≤ 2^L`. -/
theorem cut5 {x : ℝ} {a b c : ℤ} {K : ℝ} {L : ℕ} (hy : Irrational ((M : ℝ) * x))
    (ha0 : a ≠ 0) (root : (a : ℝ) * ((M : ℝ) * x) ^ 2 + b * ((M : ℝ) * x) + c = 0) (hK : 1 ≤ K)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) (hKL : K ≤ 2 ^ L) {s e : ℕ}
    (seg : Segments (dig x) 13 55 5 s e) : e ≤ 18 * s + 17 * L + 5841 := by
  obtain ⟨c1, t1, p1, a1, g1, o1, p1a, p1b, per1, s1⟩ := seg_unconsG (by norm_num) seg
  obtain ⟨c2, t2, p2, a2, g2, o2, p2a, p2b, per2, s2⟩ := seg_unconsG (by norm_num) s1
  obtain ⟨c3, t3, p3, a3, g3, o3, p3a, p3b, per3, s3⟩ := seg_unconsG (by norm_num) s2
  obtain ⟨c4, t4, p4, a4, g4, o4, p4a, p4b, per4, s4⟩ := seg_unconsG (by norm_num) s3
  obtain ⟨c5, t5, p5, a5, g5, o5, p5a, p5b, per5, s5⟩ := seg_unconsG (by norm_num) s4
  have hend := seg_zeroG s5
  obtain ⟨P1, hP1⟩ := approxM p1a p1b (fun i h1 h2 => (per1 i h1 h2).symm)
  obtain ⟨P2, hP2⟩ := approxM p2a p2b (fun i h1 h2 => (per2 i h1 h2).symm)
  obtain ⟨P3, hP3⟩ := approxM p3a p3b (fun i h1 h2 => (per3 i h1 h2).symm)
  obtain ⟨P4, hP4⟩ := approxM p4a p4b (fun i h1 h2 => (per4 i h1 h2).symm)
  obtain ⟨P5, hP5⟩ := approxM p5a p5b (fun i h1 h2 => (per5 i h1 h2).symm)
  have K0 : (0 : ℝ) < K := by linarith
  -- block 1: Liouville
  have t1b : t1 ≤ 64 + L + 2 * c1 := by
    have sep1 := HeightTrio.quad_sep hy ha0 root hK ha hb hc P1 (q := 2 ^ c1) (by positivity)
    push_cast at sep1
    have h := lt_of_le_of_lt sep1 hP1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    have real : (2 : ℝ) ^ t1 < 2 ^ (65 + L + 2 * c1) := by
      have hM : (8 : ℝ) * M < 2 ^ 65 := by norm_num [M]
      have e : (2 : ℝ) ^ (65 + L + 2 * c1) = 2 ^ 65 * 2 ^ L * ((2 : ℝ) ^ c1) ^ 2 := by
        rw [pow_add, pow_add, ← pow_mul, mul_comm c1 2]
      rw [e]
      have : (2 : ℝ) ^ t1 < 8 * M * K * ((2 : ℝ) ^ c1) ^ 2 := by nlinarith
      calc (2 : ℝ) ^ t1 < 8 * M * K * ((2 : ℝ) ^ c1) ^ 2 := this
        _ ≤ 2 ^ 65 * 2 ^ L * ((2 : ℝ) ^ c1) ^ 2 := by gcongr
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 real
    omega
  -- pair (2, 3)
  have pd := pair_data hy ha0 root hK ha hb hc hKL o2 a3 g3 o3 hP2 hP3
  dsimp only at pd
  obtain ⟨q0, r0, A0, nest, aA, dB, l0, u0, left, right⟩ := pd
  obtain ⟨D1, D2, D4⟩ := D_facts
  have first : (2 : ℤ) ^ c2 ≤ ((3 + 2 * M) * (2 * M) * 2 ^ 55 * 2 ^ L) * (2 ^ c1) ^ 2 := by
    calc (2 : ℤ) ^ c2 ≤ 2 ^ (119 + L + 2 * c1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 64 * 2 ^ 55 * 2 ^ L * (2 ^ c1) ^ 2 := by
          rw [show 119 + L + 2 * c1 = 64 + 55 + L + c1 * 2 by ring, pow_add, pow_add, pow_add,
            pow_mul]
      _ ≤ _ := by gcongr; norm_num [M]
  have tb := PeriodicHeightNormD.three_blocksD q0 r0 A0 (by positivity) (by positivity) D1 first
    nest aA dB l0 u0 left right
  have t3b := three_exp A0 (A_le L) D4 tb
  -- pair (4, 5)
  have pd' := pair_data hy ha0 root hK ha hb hc hKL o4 a5 g5 o5 hP4 hP5
  dsimp only at pd'
  obtain ⟨q0', r0', -, nest', -, dB', l0', u0', left', right'⟩ := pd'
  have tw := PeriodicHeightNormD.two_blocksD q0' r0' A0 (by positivity) D1 nest' aA dB' l0' u0'
    left' right'
  have qb : (2 : ℤ) ^ c4 ≤ 2 ^ (t3 + 55) := pow_le_pow_right₀ (by norm_num) (by omega)
  have t5b := two_exp A0 (A_le L) D2 D4 q0' qb tw
  omega

/-- `M x` is irrational with `x`. -/
theorem irrM {x : ℝ} (hx : Irrational x) : Irrational ((M : ℝ) * x) :=
  hx.natCast_mul (by norm_num [M])

/-- `M x = (M/3) (3x)` is irrational with `3x`. -/
theorem irrM3 {x : ℝ} (hx : Irrational (3 * x)) : Irrational ((M : ℝ) * x) := by
  have h := hx.natCast_mul (m := 1230034524697113135) (by norm_num)
  have e : ((1230034524697113135 : ℕ) : ℝ) * (3 * x) = (M : ℝ) * x := by
    norm_num [M]; ring
  rwa [e] at h

/-- No hit on `[N, E)` makes the digits of `x` five periodic blocks on `[N + 3, E − 9)`. -/
theorem segments_of_miss {x : ℝ} {N E : ℕ} (hn : ∀ i, N ≤ i → i < E → ¬FiveCycleUpper.HitM x i) :
    Segments (dig x) 13 55 5 (N + 3) (E - 9) :=
  FiveCycleSegments.window_segments x N E fun j h1 h2 =>
    FiveCycleUpper.legal_of_miss (hn j h1 h2)

-- v4.36 port: `Real` arithmetic is no longer irreducible here; checks through the literal `M`
-- recurse deeper, and the `constructorNameAsVariable` linter recurses through them.
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
/-- **The `{43, 55, 67}` joint height window**: `[N, 18N + 17 log₂ H + 8030)`. -/
theorem height_window_joint {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 18 * N + 17 * Nat.log 2 H + 8030 ∧ FiveCycleUpper.HitM x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have root' : ((a : ℤ) : ℝ) * ((M : ℝ) * x) ^ 2 + ((M * b : ℤ) : ℝ) * ((M : ℝ) * x) +
      ((M ^ 2 * c : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination (M : ℝ) ^ 2 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have M0 : (1 : ℝ) ≤ M := by norm_num [M]
  have MM : (M : ℝ) ^ 2 < 2 ^ 124 := by norm_num [M]
  have hKL : (M : ℝ) ^ 2 * H ≤ 2 ^ (Nat.log 2 H + 125) := by
    rw [show Nat.log 2 H + 125 = (Nat.log 2 H + 1) + 124 by ring, pow_add]
    nlinarith [show (0 : ℝ) ≤ H by positivity]
  have M2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  by_contra! hn
  have := cut5 (K := (M : ℝ) ^ 2 * H) (L := Nat.log 2 H + 125) (irrM hx) ha0 root'
    (by nlinarith) (by nlinarith [abs_nonneg (a : ℝ)])
    (by
      push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)]
      have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (M : ℝ))
      have h2 : (M : ℝ) * H ≤ (M : ℝ) ^ 2 * H := by
        have : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith)
    (by
      push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)]
      nlinarith [abs_nonneg (c : ℝ)])
    hKL (segments_of_miss (E := 18 * N + 17 * Nat.log 2 H + 8030) hn)
  omega

-- v4.36 port: `Real` arithmetic is no longer irreducible here; checks through the literal `M`
-- recurse deeper, and the `constructorNameAsVariable` linter recurses through them.
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
/-- **Uniform form** (height of `3x`): `HeightMenu.Uniform HitM 18 17 7979`. -/
theorem uniform_joint : HeightMenu.Uniform FiveCycleUpper.HitM 18 17 7979 := by
  intro x a b c H hy3 ha0 root hH1 ha hb hc N
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  set m : ℤ := 1230034524697113135 with hm
  have mM : ((m : ℤ) : ℝ) * (3 * x) = (M : ℝ) * x := by
    simp only [hm]; norm_num [M]; ring
  have root' : ((a : ℤ) : ℝ) * ((M : ℝ) * x) ^ 2 + ((m * b : ℤ) : ℝ) * ((M : ℝ) * x) +
      ((m ^ 2 * c : ℤ) : ℝ) = 0 := by
    rw [← mM]; push_cast; linear_combination ((m : ℤ) : ℝ) ^ 2 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have m1 : (1 : ℝ) ≤ ((m : ℤ) : ℝ) := by simp only [hm]; norm_num
  have mm : ((m : ℤ) : ℝ) ^ 2 < 2 ^ 121 := by simp only [hm]; norm_num
  have hKL : ((m : ℤ) : ℝ) ^ 2 * H ≤ 2 ^ (Nat.log 2 H + 122) := by
    rw [show Nat.log 2 H + 122 = (Nat.log 2 H + 1) + 121 by ring, pow_add]
    nlinarith [show (0 : ℝ) ≤ H by positivity]
  have m2 : (1 : ℝ) ≤ ((m : ℤ) : ℝ) ^ 2 := by nlinarith
  by_contra! hn
  have miss : ∀ i, N ≤ i → i < 18 * N + 17 * Nat.log 2 H + 7979 → ¬FiveCycleUpper.HitM x i :=
    fun i h1 h2 => hn i h1 (by exact_mod_cast h2)
  have := cut5 (K := ((m : ℤ) : ℝ) ^ 2 * H) (L := Nat.log 2 H + 122) (irrM3 hy3) ha0 root'
    (by nlinarith) (by nlinarith [abs_nonneg (a : ℝ)])
    (by
      push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℤ) : ℝ))]
      have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ((m : ℤ) : ℝ))
      have h2 : ((m : ℤ) : ℝ) * H ≤ ((m : ℤ) : ℝ) ^ 2 * H := by
        have : ((m : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith)
    (by
      push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℤ) : ℝ) ^ 2)]
      nlinarith [abs_nonneg (c : ℝ)])
    hKL (segments_of_miss miss)
  omega

/-- **The `{43, 55, 67}` height coefficient lies in `[5, 17]`.** -/
theorem coefficient_joint :
    HeightMenu.Uniform FiveCycleUpper.HitM 18 17 7979 ∧
      ∀ α β γ : ℝ, HeightMenu.Uniform FiveCycleUpper.HitM α β γ → 5 ≤ β := by
  refine ⟨uniform_joint, fun α β γ h => ?_⟩
  by_contra! hb
  exact FiveCycleBaselineLower.obstruction hb h

end NormalNumbers.SqrtTwoRoutes.FiveCycleJoint
