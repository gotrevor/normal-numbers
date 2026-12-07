/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PolyCarry

/-!
# Ones of an algebraic number of degree `D`, by counting gap witnesses 🧮

The counting step for `PolyCarry.witness`.  Fix `y ∈ [0, 1)` with `Σ_{j ≤ D} cf j · y^j = 0`,
`cf D > 0`, `D ≥ 2`, and no rational root.  `S = onesCount y N`.

* `sum_Qp_le`: `Σ_{R<N} Qp j R ≤ (S + 1)^j`.
* `card_sums_le`: at most `S^j` values `s ≤ N` are sums of `j` support positions.
* `U = {0} ∪ A ∪ … ∪ (D-1)A` (`InU`); `prevU R` the last element of `U` at or before `R`,
  `nextL R` the first sum of `1..D-1` support positions after `R`; the gap `L = nextL - prevU`.
* Witnesses: `L ≥ Lmin N` and `R - prevU R < L / (2 (D+1))`; each has `Tp R ≥ 1`
  (`PolyCarry.witness`, `PolyCarry.poly_gap` at `h = L / (2(D+1))`).  Short gaps inject into
  `U × range Lmin`; every `R` in a long gap maps to a witness of its own gap with fibres
  `≤ 4 (D + 1)`.
* **`poly_ones`** (explicit, every `N`): `N ≤ K₁ (S+1)^D + K₂ (S+1)^(D-1) (log₂ N + 1)`.

Weight.  The classical Bailey-Borwein-Crandall-Pomerance digit-sum bound for algebraic numbers
(up to the logarithm), by an elementary integer-carry argument; the bound is not new.
-/

namespace NormalNumbers.SqrtTwoRoutes.PolyOnes

open NormalNumbers TriplePin TwoFrequency WindowedBlock EightBridge OnesTransfer QuadraticOnes
  PolyCarry
open scoped Classical

/-! ## The sum of the tails -/

lemma double_le_gen (y : ℝ) (hy0 : 0 ≤ y) (j N : ℕ) :
    ∑ R ∈ Finset.range N, ∑ k ∈ Finset.range R, (dg y k : ℝ) * Qp y j (R - 1 - k) ≤
      (onesCount y N : ℝ) * ∑ m ∈ Finset.range N, Qp y j m := by
  rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun k => Finset.Ioo k N)
    (by intro R k; simp only [Finset.mem_range, Finset.mem_Ioo]; omega)]
  have hinner : ∀ k ∈ Finset.range N,
      ∑ R ∈ Finset.Ioo k N, (dg y k : ℝ) * Qp y j (R - 1 - k) ≤
        (dg y k : ℝ) * ∑ m ∈ Finset.range N, Qp y j m := by
    intro k _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hinj : ∀ R₁ ∈ Finset.Ioo k N, ∀ R₂ ∈ Finset.Ioo k N,
        R₁ - 1 - k = R₂ - 1 - k → R₁ = R₂ := by
      intro R₁ h₁ R₂ h₂ e; simp only [Finset.mem_Ioo] at h₁ h₂; omega
    rw [← Finset.sum_image (g := fun R => R - 1 - k) (f := fun m => Qp y j m) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => Qp_nonneg y hy0 j m
    intro m hm
    simp only [Finset.mem_image, Finset.mem_Ioo] at hm
    obtain ⟨R, ⟨h1, h2⟩, rfl⟩ := hm
    simp only [Finset.mem_range]; omega
  calc _ ≤ ∑ k ∈ Finset.range N, (dg y k : ℝ) * ∑ m ∈ Finset.range N, Qp y j m :=
        Finset.sum_le_sum hinner
    _ = _ := by rw [← Finset.sum_mul, onesCount_sum]

lemma sum_Qp_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) (j : ℕ) :
    ∑ R ∈ Finset.range N, Qp y j R ≤ ((onesCount y N : ℝ) + 1) ^ j := by
  induction j with
  | zero => simp [Qp_zero]
  | succ j ih =>
    set S : ℝ := ((onesCount y N : ℕ) : ℝ)
    have hS0 : 0 ≤ S := Nat.cast_nonneg _
    simp_rw [Qp_succ]
    rw [Finset.sum_add_distrib]
    have h1 := double_le_gen y hy0 j N
    have h2 : ∑ R ∈ Finset.range N, orb y R * y ^ j ≤ S + 1 := by
      refine le_trans (Finset.sum_le_sum fun R _ => ?_) (sum_theta_le y N)
      have := orb_nonneg y R
      have h := pow_le_one₀ hy0 hy1.le (n := j)
      nlinarith
    set X := ∑ m ∈ Finset.range N, Qp y j m
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun m _ => Qp_nonneg y hy0 j m
    have h3 : S * X ≤ S * (S + 1) ^ j := mul_le_mul_of_nonneg_left ih hS0
    rcases j with _ | j
    · have : X = 0 := by simp [X, Qp_zero]
      rw [this] at h1; simp only [mul_zero] at h1
      rw [zero_add, pow_one]; linarith
    · have hp : S + 1 ≤ (S + 1) ^ (j + 1) := by
        have : (1 : ℝ) ≤ (S + 1) ^ j := one_le_pow₀ (by linarith)
        rw [pow_succ]; nlinarith
      have : (S + 1) ^ (j + 1 + 1) = S * (S + 1) ^ (j + 1) + (S + 1) ^ (j + 1) := by ring
      linarith

/-! ## Counting sums of support positions -/

/-- The ones below `N`. -/
noncomputable def onesBelow (y : ℝ) (N : ℕ) : Finset ℕ := (Finset.range N).filter fun k => dg y k = 1

/-- Sums of `j` support positions, up to `N`. -/
noncomputable def sumsUpTo (y : ℝ) (j N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun s => IsSum y j s

lemma card_sums_le (y : ℝ) (N : ℕ) (j : ℕ) : (sumsUpTo y j N).card ≤ onesCount y N ^ j := by
  induction j with
  | zero =>
    have : sumsUpTo y 0 N ⊆ {0} := by
      intro s hs
      simp only [sumsUpTo, Finset.mem_filter, isSum_zero] at hs
      simp [hs.2]
    simpa using Finset.card_le_card this
  | succ j ih =>
    have hsub : sumsUpTo y (j + 1) N ⊆
        (sumsUpTo y j N ×ˢ onesBelow y N).image fun p => p.1 + (p.2 + 1) := by
      intro s hs
      simp only [sumsUpTo, Finset.mem_filter, Finset.mem_range, isSum_succ] at hs
      obtain ⟨hsN, k, hd, hks, hs'⟩ := hs
      simp only [Finset.mem_image, Finset.mem_product, sumsUpTo, onesBelow, Finset.mem_filter,
        Finset.mem_range, Prod.exists]
      exact ⟨s - (k + 1), k, ⟨⟨by omega, hs'⟩, by omega, hd⟩, by omega⟩
    calc (sumsUpTo y (j + 1) N).card ≤ _ := Finset.card_le_card hsub
      _ ≤ (sumsUpTo y j N ×ˢ onesBelow y N).card := Finset.card_image_le
      _ = (sumsUpTo y j N).card * onesCount y N := by
          rw [Finset.card_product]; rfl
      _ ≤ onesCount y N ^ j * onesCount y N := Nat.mul_le_mul_right _ ih
      _ = onesCount y N ^ (j + 1) := by ring

/-- `s ∈ U = {0} ∪ A ∪ … ∪ (D-1)A`. -/
def InU (y : ℝ) (D s : ℕ) : Prop := ∃ j < D, IsSum y j s

/-- `s` is a sum of `1..D-1` support positions. -/
def InLow (y : ℝ) (D s : ℕ) : Prop := ∃ j, 1 ≤ j ∧ j < D ∧ IsSum y j s

lemma InLow.inU {y : ℝ} {D s : ℕ} (h : InLow y D s) : InU y D s := by
  obtain ⟨j, -, hj, hs⟩ := h; exact ⟨j, hj, hs⟩

lemma InU.inLow {y : ℝ} {D s : ℕ} (h : InU y D s) (hs : 0 < s) : InLow y D s := by
  obtain ⟨j, hj, hjs⟩ := h
  rcases j with _ | j
  · rw [isSum_zero] at hjs; omega
  · exact ⟨j + 1, by omega, hj, hjs⟩

lemma card_U_le (y : ℝ) (D N : ℕ) :
    ((Finset.range (N + 1)).filter (InU y D)).card ≤ D * (onesCount y N + 1) ^ (D - 1) := by
  have hsub : (Finset.range (N + 1)).filter (InU y D) ⊆
      (Finset.range D).biUnion fun j => sumsUpTo y j N := by
    intro s hs
    simp only [Finset.mem_filter] at hs
    obtain ⟨hsN, j, hj, hjs⟩ := hs
    simp only [Finset.mem_biUnion, Finset.mem_range, sumsUpTo, Finset.mem_filter]
    exact ⟨j, hj, Finset.mem_range.1 hsN, hjs⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range D, (sumsUpTo y j N).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range D, (onesCount y N + 1) ^ (D - 1) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' := Finset.mem_range.1 hj
        calc (sumsUpTo y j N).card ≤ onesCount y N ^ j := card_sums_le y N j
          _ ≤ (onesCount y N + 1) ^ j := Nat.pow_le_pow_left (by omega) j
          _ ≤ (onesCount y N + 1) ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = D * (onesCount y N + 1) ^ (D - 1) := by rw [Finset.sum_const, Finset.card_range]; rfl

/-! ## The prefix one-count pays for the logarithm

`polynomial_prefix`:
every window `[B^r, B^(r+1))`, `B = 2^(D + M + 1)`, holds a one, so `N + 1 ≤ 2^((D+M+1)(S+1))`. -/

lemma count_mono (y : ℝ) {a b : ℕ} (hab : a ≤ b) : onesCount y a ≤ onesCount y b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

lemma count_strict (y : ℝ) {a b i : ℕ} (ha : a ≤ i) (hb : i < b) (hi : dg y i = 1) :
    onesCount y a < onesCount y b := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne (Finset.filter_subset_filter _ (Finset.range_mono (by omega))) ?_
  intro heq
  have hm : i ∈ (Finset.range b).filter (fun n => dg y n = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hi⟩
  rw [← heq] at hm
  have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  omega

/-- Each of the disjoint intervals `[B^j, B^(j+1))` contributes a one. -/
theorem prefix_lt_power (y : ℝ) (B : ℕ) (hB : 1 ≤ B)
    (gap : ∀ h ≥ 1, ∃ i, h ≤ i ∧ i < B * h ∧ dg y i = 1) (N : ℕ) :
    N < B ^ (onesCount y N + 1) := by
  have grow : ∀ r : ℕ, r ≤ onesCount y (B ^ r) := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      obtain ⟨i, hlo, hhi, hi⟩ := gap (B ^ r) (Nat.one_le_pow _ _ hB)
      rw [← pow_succ'] at hhi
      exact (count_strict y hlo hhi hi).trans_le' ih
  by_contra! hf
  have h := (grow (onesCount y N + 1)).trans (count_mono y hf)
  omega

/-- **`N + 1 ≤ 2^((D + M + 1)(S(N) + 1))`** (`polynomial_prefix`). -/
theorem polynomial_prefix {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 1 ≤ D)
    {cf : ℕ → ℤ} (hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0)
    (hnr : ∀ r : ℚ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r : ℝ) ^ j ≠ 0) (N : ℕ) :
    N + 1 ≤ 2 ^ ((D + cM D cf + 1) * (onesCount y N + 1)) := by
  let C := D + cM D cf + 1
  have hC : D + cM D cf ≤ 2 ^ C := by
    have : C < 2 ^ C := Nat.lt_pow_self (by decide)
    dsimp [C] at *
    omega
  have h := prefix_lt_power y (2 ^ C) (Nat.one_le_two_pow) (fun n hn => by
    obtain ⟨i, hi, hlt, hd⟩ := poly_gap hy0 hy1 hD hpoly hnr n
    refine ⟨i, hi, hlt.trans_le ?_, hd⟩
    calc D * n + cM D cf ≤ D * n + cM D cf * n := by gcongr; exact Nat.le_mul_of_pos_right _ hn
      _ = (D + cM D cf) * n := by ring
      _ ≤ 2 ^ C * n := Nat.mul_le_mul_right _ hC) N
  simpa only [C, pow_mul] using (Nat.succ_le_of_lt h)

/-! ## Gaps of `U` -/

/-- The last element of `U` at or before `R`. -/
noncomputable def prevU (y : ℝ) (D R : ℕ) : ℕ := Nat.findGreatest (InU y D) R

/-- The first sum of `1..D-1` support positions after `R`. -/
noncomputable def nextL (y : ℝ) (D : ℕ) (hex : ∀ R, ∃ t, R < t ∧ InLow y D t) (R : ℕ) : ℕ :=
  Nat.find (hex R)

/-- The gap length. -/
noncomputable def gapL (y : ℝ) (D : ℕ) (hex : ∀ R, ∃ t, R < t ∧ InLow y D t) (R : ℕ) : ℕ :=
  nextL y D hex R - prevU y D R

/-- `Σ_{j<D} |cf j|`. -/
def cK (D : ℕ) (cf : ℕ → ℤ) : ℕ := ∑ j ∈ Finset.range D, (cf j).natAbs

/-- The minimum long-gap length at scale `2^ℓ`. -/
def Lmin (D : ℕ) (cf : ℕ → ℤ) (ℓ i0 : ℕ) : ℕ :=
  2 * (cM D cf + cK D cf + D * ℓ + (i0 + 1) * (D - 1) + 1) + 2 * (D + 1)

lemma inU_zero (y : ℝ) {D : ℕ} (hD : 1 ≤ D) : InU y D 0 := ⟨0, by omega, (isSum_zero y 0).2 rfl⟩

lemma prevU_spec (y : ℝ) {D : ℕ} (hD : 1 ≤ D) (R : ℕ) :
    prevU y D R ≤ R ∧ InU y D (prevU y D R) ∧ ∀ s, prevU y D R < s → s ≤ R → ¬ InU y D s :=
  ⟨Nat.findGreatest_le R, Nat.findGreatest_spec (P := InU y D) (Nat.zero_le R) (inU_zero y hD),
    fun _ h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩

lemma nextL_spec (y : ℝ) {D : ℕ} (hex : ∀ R, ∃ t, R < t ∧ InLow y D t) (R : ℕ) :
    R < nextL y D hex R ∧ InLow y D (nextL y D hex R) ∧
      ∀ s, R < s → s < nextL y D hex R → ¬ InLow y D s :=
  ⟨(Nat.find_spec (hex R)).1, (Nat.find_spec (hex R)).2,
    fun _ h1 h2 h3 => Nat.find_min (hex R) h2 ⟨h1, h3⟩⟩

lemma same_gap (y : ℝ) {D : ℕ} (hD : 1 ≤ D) (hex : ∀ R, ∃ t, R < t ∧ InLow y D t) {R R' : ℕ}
    (h1 : prevU y D R ≤ R') (h2 : R' ≤ R) :
    prevU y D R' = prevU y D R ∧ nextL y D hex R' = nextL y D hex R := by
  obtain ⟨a1, a2, a3⟩ := prevU_spec y hD R
  obtain ⟨b1, b2, b3⟩ := prevU_spec y hD R'
  obtain ⟨c1, c2, c3⟩ := nextL_spec y hex R
  obtain ⟨d1, d2, d3⟩ := nextL_spec y hex R'
  refine ⟨le_antisymm ?_ (Nat.le_findGreatest h1 a2), le_antisymm ?_ ?_⟩
  · by_contra hc; push Not at hc
    exact a3 _ hc (by omega) b2
  · exact Nat.find_min' (hex R') ⟨by omega, c2⟩
  · by_contra hc; push Not at hc
    by_cases hR : nextL y D hex R' ≤ R
    · exact a3 _ (by omega) hR d2.inU
    · exact c3 _ (by omega) hc d2

section count

variable {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 2 ≤ D) {cf : ℕ → ℤ}
  (hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * y ^ j = 0)
  (hnr : ∀ r : ℚ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r : ℝ) ^ j ≠ 0)

include hy0 hy1 hD hpoly hnr in
lemma exists_low (R : ℕ) : ∃ t, R < t ∧ InLow y D t := by
  obtain ⟨i, hi, -, hd⟩ := poly_gap hy0 hy1 (by omega) hpoly hnr R
  exact ⟨i + 1, by omega, 1, le_rfl, by omega,
    (isSum_succ y 0 _).2 ⟨i, hd, le_rfl, (isSum_zero y _).2 (by omega)⟩⟩

include hy0 hy1 hD hpoly hnr in
/-- **A long gap's first part is all witnesses.** -/
theorem witness_of_gap (ha : 0 < cf D) {i0 : ℕ} (hi0 : dg y i0 = 1) {R ℓ : ℕ}
    (hRℓ : R + 1 ≤ 2 ^ ℓ)
    (hL : Lmin D cf ℓ i0 ≤ gapL y D (exists_low hy0 hy1 hD hpoly hnr) R)
    (hpos : R - prevU y D R < gapL y D (exists_low hy0 hy1 hD hpoly hnr) R / (2 * (D + 1))) :
    1 ≤ Tp y D cf R := by
  set hex := exists_low hy0 hy1 hD hpoly hnr
  obtain ⟨hsR, hsU, -⟩ := prevU_spec y (by omega : 1 ≤ D) R
  obtain ⟨hRt, -, htmin⟩ := nextL_spec y hex R
  have hgL : gapL y D hex R = nextL y D hex R - prevU y D R := rfl
  rw [hgL] at hL hpos
  generalize prevU y D R = s at hsR hsU hL hpos
  generalize nextL y D hex R = t at hRt htmin hL hpos
  obtain ⟨j', hj', hjs⟩ := hsU
  set h := (t - s) / (2 * (D + 1)) with hh
  obtain ⟨i, hi1, hi2, hdi⟩ := poly_gap hy0 hy1 (by omega) hpoly hnr h
  have hF : Free y (D - 1) R (t - R - 1) := by
    intro k hk1 hk2 u hu hRu
    exact htmin u hRu.1 (by omega) ⟨k, hk1, by omega, hu⟩
  refine witness hy0 hy1 (by omega) hpoly ha (by omega : j' + 1 ≤ D) hjs hsR (by omega) hdi hF ?_
  -- the exponent bookkeeping
  have hmul : h * (2 * (D + 1)) ≤ t - s := Nat.div_mul_le_self _ _
  have e1 : h * (2 * (D + 1)) = 2 * (D * h) + 2 * h := by ring
  unfold Lmin at hL
  set P := (i0 + 1) * (D - 1)
  set e := i - (R - s) + 1
  set g := t - R - 1
  have hexp : cK D cf + D * ℓ + e + P ≤ g := by
    simp only [e, g]; omega
  -- reals
  have hK : (∑ j ∈ Finset.range D, |(cf j : ℝ)|) < 2 ^ cK D cf := by
    have h1 : (∑ j ∈ Finset.range D, |(cf j : ℝ)|) = (cK D cf : ℝ) := by
      unfold cK; push_cast
      apply Finset.sum_congr rfl; intro j _; rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]; exact_mod_cast Nat.lt_two_pow_self
  have hR : ((R : ℝ) + 1) ^ D ≤ 2 ^ (D * ℓ) := by
    have : ((R : ℝ) + 1) ≤ 2 ^ ℓ := by exact_mod_cast hRℓ
    calc ((R : ℝ) + 1) ^ D ≤ (2 ^ ℓ) ^ D := pow_le_pow_left₀ (by positivity) this D
      _ = 2 ^ (D * ℓ) := by rw [← pow_mul, mul_comm]
  have hy : 1 ≤ y ^ (D - 1) * 2 ^ P := by
    have h0 := orb_large y (Nat.zero_le i0) hi0
    rw [orb_zero_of hy0 hy1, Nat.sub_zero] at h0
    have := one_le_pow₀ h0 (n := D - 1)
    calc (1 : ℝ) ≤ (2 ^ (i0 + 1) * y) ^ (D - 1) := this
      _ = y ^ (D - 1) * 2 ^ P := by simp only [P]; rw [mul_pow, ← pow_mul]; ring
  have ha1 : (1 : ℝ) ≤ cf D := by exact_mod_cast ha
  have hg : (2 : ℝ) ^ (cK D cf + D * ℓ + e) * 2 ^ P ≤ 2 ^ g := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
  have hRp : (0 : ℝ) < ((R : ℝ) + 1) ^ D * 2 ^ e := by positivity
  have hyp : (0 : ℝ) ≤ y ^ (D - 1) := pow_nonneg hy0 _
  calc (∑ j ∈ Finset.range D, |(cf j : ℝ)|) * ((R : ℝ) + 1) ^ D * 2 ^ e
      = (∑ j ∈ Finset.range D, |(cf j : ℝ)|) * (((R : ℝ) + 1) ^ D * 2 ^ e) := by ring
    _ < 2 ^ cK D cf * (((R : ℝ) + 1) ^ D * 2 ^ e) := mul_lt_mul_of_pos_right hK hRp
    _ ≤ 2 ^ cK D cf * (2 ^ (D * ℓ) * 2 ^ e) := by gcongr
    _ = 2 ^ (cK D cf + D * ℓ + e) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (cK D cf + D * ℓ + e) * (y ^ (D - 1) * 2 ^ P) :=
        le_mul_of_one_le_right (by positivity) hy
    _ = y ^ (D - 1) * (2 ^ (cK D cf + D * ℓ + e) * 2 ^ P) := by ring
    _ ≤ y ^ (D - 1) * 2 ^ g := mul_le_mul_of_nonneg_left hg hyp
    _ ≤ (cf D : ℝ) * y ^ (D - 1) * 2 ^ g := by
        have : (0 : ℝ) ≤ y ^ (D - 1) * 2 ^ g := by positivity
        nlinarith

include hy0 hy1 hD hpoly hnr in
/-- **The count of witnesses** at scale `N ≤ 2^ℓ`: `N ≤ |U ∩ [0,N]| · Lmin + 4 (D+1) |Wit|`. -/
theorem count_main (ha : 0 < cf D) {i0 : ℕ} (hi0 : dg y i0 = 1) (N ℓ : ℕ) (hN : N ≤ 2 ^ ℓ) :
    ∃ Wit : Finset ℕ, Wit ⊆ Finset.range N ∧ (∀ R ∈ Wit, 1 ≤ Tp y D cf R) ∧
      N ≤ ((Finset.range (N + 1)).filter (InU y D)).card * Lmin D cf ℓ i0 +
        4 * (D + 1) * Wit.card := by
  set hex := exists_low hy0 hy1 hD hpoly hnr
  have hD1 : 1 ≤ D := by omega
  set Lm := Lmin D cf ℓ i0
  have hLm : 2 * (D + 1) ≤ Lm := by simp only [Lm, Lmin]; omega
  set Wit := (Finset.range N).filter fun R =>
    Lm ≤ gapL y D hex R ∧ R - prevU y D R < gapL y D hex R / (2 * (D + 1))
  set Short := (Finset.range N).filter fun R => gapL y D hex R < Lm
  set Long := (Finset.range N).filter fun R => Lm ≤ gapL y D hex R
  set Uf := (Finset.range (N + 1)).filter (InU y D)
  refine ⟨Wit, Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR
    simp only [Wit, Finset.mem_filter, Finset.mem_range] at hR
    exact witness_of_gap hy0 hy1 hD hpoly hnr ha hi0 (by omega) hR.2.1 hR.2.2
  have hcover : Finset.range N ⊆ Short ∪ Long := by
    intro R hR
    simp only [Finset.mem_union, Short, Long, Finset.mem_filter]
    by_cases h : gapL y D hex R < Lm
    · exact Or.inl ⟨hR, h⟩
    · exact Or.inr ⟨hR, by omega⟩
  have hShort : Short.card ≤ Uf.card * Lm := by
    have hmap : ∀ R ∈ Short, (prevU y D R, R - prevU y D R) ∈ Uf ×ˢ Finset.range Lm := by
      intro R hR
      simp only [Short, Finset.mem_filter, Finset.mem_range] at hR
      obtain ⟨a1, a2, -⟩ := prevU_spec y hD1 R
      obtain ⟨c1, -, -⟩ := nextL_spec y hex R
      have : gapL y D hex R = nextL y D hex R - prevU y D R := rfl
      simp only [Finset.mem_product, Uf, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, a2⟩, by omega⟩
    have hinj : Set.InjOn (fun R => (prevU y D R, R - prevU y D R)) Short := by
      intro R₁ _ R₂ _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have := (prevU_spec y hD1 R₁).1
      have := (prevU_spec y hD1 R₂).1
      omega
    have := Finset.card_le_card_of_injOn _ hmap hinj
    rwa [Finset.card_product, Finset.card_range] at this
  have hLong : Long.card ≤ 4 * (D + 1) * Wit.card := by
    set φ : ℕ → ℕ := fun R => prevU y D R + (R - prevU y D R) % (gapL y D hex R / (2 * (D + 1)))
    have key : ∀ R ∈ Long, prevU y D (φ R) = prevU y D R ∧ gapL y D hex (φ R) = gapL y D hex R ∧
        φ R ≤ R ∧ prevU y D R ≤ φ R ∧ 0 < gapL y D hex R / (2 * (D + 1)) := by
      intro R hR
      simp only [Long, Finset.mem_filter] at hR
      have hpos : 0 < gapL y D hex R / (2 * (D + 1)) := Nat.div_pos (by omega) (by omega)
      have hs := (prevU_spec y hD1 R).1
      have hm := Nat.mod_le (R - prevU y D R) (gapL y D hex R / (2 * (D + 1)))
      have hle : φ R ≤ R := by simp only [φ]; omega
      have hge : prevU y D R ≤ φ R := by simp only [φ]; omega
      obtain ⟨g1, g2⟩ := same_gap y hD1 hex hge hle
      refine ⟨g1, ?_, hle, hge, hpos⟩
      simp only [gapL]; rw [g1, g2]
    have Hf : ∀ R ∈ Long, φ R ∈ Wit := by
      intro R hR
      obtain ⟨k1, k2, k3, k4, k5⟩ := key R hR
      simp only [Long, Finset.mem_filter, Finset.mem_range] at hR
      simp only [Wit, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by rw [k2]; exact hR.2, ?_⟩
      rw [k1, k2]
      have : φ R - prevU y D R = (R - prevU y D R) % (gapL y D hex R / (2 * (D + 1))) := by
        simp only [φ]; omega
      rw [this]; exact Nat.mod_lt _ k5
    have hn : ∀ b ∈ Wit, (Long.filter fun R => φ R = b).card ≤ 4 * (D + 1) := by
      intro b _
      have hmap : ∀ R ∈ Long.filter (fun R => φ R = b),
          (R - prevU y D R) / (gapL y D hex R / (2 * (D + 1))) ∈ Finset.range (4 * (D + 1)) := by
        intro R hR
        simp only [Finset.mem_filter] at hR
        obtain ⟨-, -, -, -, k5⟩ := key R hR.1
        have hR' := hR.1
        simp only [Long, Finset.mem_filter] at hR'
        obtain ⟨c1, -, -⟩ := nextL_spec y hex R
        have hs := (prevU_spec y hD1 R).1
        have hgl : gapL y D hex R = nextL y D hex R - prevU y D R := rfl
        have h1 := Nat.lt_mul_div_succ (gapL y D hex R) (by omega : 0 < 2 * (D + 1))
        generalize gapL y D hex R / (2 * (D + 1)) = hh at k5 h1 ⊢
        have e1 : 2 * (D + 1) * (hh + 1) = 2 * (D * hh) + 2 * hh + 2 * D + 2 := by ring
        have e2 : 4 * (D + 1) * hh = 4 * (D * hh) + 4 * hh := by ring
        have hDh : D ≤ D * hh := Nat.le_mul_of_pos_right D k5
        have h2 : R - prevU y D R < 4 * (D + 1) * hh := by omega
        simp only [Finset.mem_range]
        exact (Nat.div_lt_iff_lt_mul k5).2 h2
      have hinj : Set.InjOn (fun R => (R - prevU y D R) / (gapL y D hex R / (2 * (D + 1))))
          (Long.filter fun R => φ R = b) := by
        intro R₁ h₁ R₂ h₂ e
        have h₁' := Finset.mem_coe.1 h₁
        have h₂' := Finset.mem_coe.1 h₂
        simp only [Finset.mem_filter] at h₁' h₂'
        obtain ⟨a1, a2, -, -, -⟩ := key R₁ h₁'.1
        obtain ⟨b1, b2, -, -, -⟩ := key R₂ h₂'.1
        have hs : prevU y D R₁ = prevU y D R₂ := by rw [← a1, ← b1, h₁'.2, h₂'.2]
        have hL : gapL y D hex R₁ = gapL y D hex R₂ := by rw [← a2, ← b2, h₁'.2, h₂'.2]
        have e1 : φ R₁ = φ R₂ := h₁'.2.trans h₂'.2.symm
        simp only [φ] at e1
        rw [hs, hL] at e1
        have hm := Nat.add_left_cancel e1
        simp only at e
        rw [hs, hL] at e
        have d1 := Nat.div_add_mod (R₁ - prevU y D R₂) (gapL y D hex R₂ / (2 * (D + 1)))
        have d2 := Nat.div_add_mod (R₂ - prevU y D R₂) (gapL y D hex R₂ / (2 * (D + 1)))
        rw [e, hm] at d1
        have hq : R₁ - prevU y D R₂ = R₂ - prevU y D R₂ := d1.symm.trans d2
        have := (prevU_spec y hD1 R₁).1
        have := (prevU_spec y hD1 R₂).1
        omega
      have := Finset.card_le_card_of_injOn _ hmap hinj
      rwa [Finset.card_range] at this
    exact Finset.card_le_mul_card_image_of_maps_to Hf (4 * (D + 1)) hn
  have hN' : N ≤ (Short ∪ Long).card := by simpa using Finset.card_le_card hcover
  have := Finset.card_union_le Short Long
  omega

/-- The constant of `poly_ones`. -/
def Kpoly (D : ℕ) (cf : ℕ → ℤ) (i0 : ℕ) : ℕ :=
  D * (2 * (cM D cf + cK D cf + (i0 + 1) * (D - 1) + 1) + 2 * (D + 1) + 2 * D * (D + cM D cf + 1)) +
    4 * (D + 1) * ∑ j ∈ Finset.range (D + 1), (cf j).natAbs

include hy0 hy1 hD hpoly hnr in
/-- **Ones of an algebraic number of degree `D`, every prefix** (no logarithm, no orientation):
there is `K` with `N ≤ K (S(N) + 1)^D` for every `N`. -/
theorem poly_ones (ha : 0 < cf D) : ∃ K : ℕ, ∀ N : ℕ, N ≤ K * (onesCount y N + 1) ^ D := by
  obtain ⟨i0, -, -, hi0⟩ := poly_gap hy0 hy1 (by omega) hpoly hnr 0
  refine ⟨Kpoly D cf i0, fun N => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hNℓ : N ≤ 2 ^ ((D + cM D cf + 1) * (onesCount y N + 1)) := by
    have := polynomial_prefix hy0 hy1 hD1 hpoly hnr N; omega
  obtain ⟨Wit, hsub, hone, hcount⟩ := count_main hy0 hy1 hD hpoly hnr ha hi0 N _ hNℓ
  have hU := card_U_le y D N
  have hW : Wit.card ≤ (∑ j ∈ Finset.range (D + 1), (cf j).natAbs) * (onesCount y N + 1) ^ D := by
    have hreal : (Wit.card : ℝ) ≤ ((∑ j ∈ Finset.range (D + 1), (cf j).natAbs : ℕ) : ℝ) *
        (((onesCount y N : ℕ) : ℝ) + 1) ^ D := by
      calc (Wit.card : ℝ) = ∑ R ∈ Wit, (1 : ℝ) := by simp
        _ ≤ ∑ R ∈ Wit, (Tp y D cf R : ℝ) :=
            Finset.sum_le_sum fun R hR => by exact_mod_cast hone R hR
        _ ≤ ∑ R ∈ Wit, ∑ j ∈ Finset.range (D + 1), |(cf j : ℝ)| * Qp y j R :=
            Finset.sum_le_sum fun R _ => by
              rw [Tp_eq hy0 hy1 hpoly]
              apply Finset.sum_le_sum; intro j _
              have := Qp_nonneg y hy0 j R
              have := le_abs_self (cf j : ℝ)
              nlinarith
        _ ≤ ∑ R ∈ Finset.range N, ∑ j ∈ Finset.range (D + 1), |(cf j : ℝ)| * Qp y j R :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ =>
              Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Qp_nonneg y hy0 j R)
        _ = ∑ j ∈ Finset.range (D + 1), |(cf j : ℝ)| * ∑ R ∈ Finset.range N, Qp y j R := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.range (D + 1), |(cf j : ℝ)| * (((onesCount y N : ℕ) : ℝ) + 1) ^ D := by
            apply Finset.sum_le_sum; intro j hj
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            refine (sum_Qp_le y hy0 hy1 N j).trans ?_
            exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) (onesCount y N); linarith)
              (by have := Finset.mem_range.1 hj; omega)
        _ = _ := by
            rw [← Finset.sum_mul]; congr 1; push_cast
            apply Finset.sum_congr rfl; intro j _; rw [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast hreal
  set S := onesCount y N
  set A := 2 * (cM D cf + cK D cf + (i0 + 1) * (D - 1) + 1) + 2 * (D + 1)
  set c := D + cM D cf + 1
  set Cf := ∑ j ∈ Finset.range (D + 1), (cf j).natAbs
  have e1 : Lmin D cf (c * (S + 1)) i0 = A + 2 * (D * c * (S + 1)) := by
    simp only [Lmin, A]; ring
  have hA : A ≤ A * (S + 1) := Nat.le_mul_of_pos_right A (by omega)
  have hLm : Lmin D cf (c * (S + 1)) i0 ≤ (A + 2 * D * c) * (S + 1) := by
    have e2 : (A + 2 * D * c) * (S + 1) = A * (S + 1) + 2 * (D * c * (S + 1)) := by ring
    omega
  have hp : (S + 1) ^ (D - 1) * (S + 1) = (S + 1) ^ D := by
    rw [← pow_succ, Nat.sub_add_cancel hD1]
  have h3 : ((Finset.range (N + 1)).filter (InU y D)).card * Lmin D cf (c * (S + 1)) i0 ≤
      D * (A + 2 * D * c) * (S + 1) ^ D := by
    calc _ ≤ (D * (S + 1) ^ (D - 1)) * ((A + 2 * D * c) * (S + 1)) := Nat.mul_le_mul hU hLm
      _ = D * (A + 2 * D * c) * ((S + 1) ^ (D - 1) * (S + 1)) := by ring
      _ = _ := by rw [hp]
  have h4 : 4 * (D + 1) * Wit.card ≤ 4 * (D + 1) * Cf * (S + 1) ^ D := by
    rw [mul_assoc (4 * (D + 1)) Cf]; exact Nat.mul_le_mul_left _ hW
  have hK : Kpoly D cf i0 = D * (A + 2 * D * c) + 4 * (D + 1) * Cf := by
    simp only [Kpoly, A, c, Cf]
  have e3 : Kpoly D cf i0 * (S + 1) ^ D =
      D * (A + 2 * D * c) * (S + 1) ^ D + 4 * (D + 1) * Cf * (S + 1) ^ D := by
    rw [hK]; ring
  omega

end count

end NormalNumbers.SqrtTwoRoutes.PolyOnes
