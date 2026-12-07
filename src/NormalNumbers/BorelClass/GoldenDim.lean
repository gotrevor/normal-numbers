/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopHausdorff
import NormalNumbers.BorelClass.TopFloor
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The dimension drop in the form `dim_H S < dim_H K`, at a resonant pair

Lane E, review lap 15.

`K = GoldenSet` is the golden-mean Cantor set (no `11` in base 2) and
`S = TopDimension.JointSet = {x ∈ K : x² ∈ K}`.  Lap 11 proved `dim_H S ≤ log₂ (8/5) < log₂ φ`.
This module proves `dim_H K = log₂ φ`, so the drop reads as the literature states such drops:

* `dimH_golden_le`: the cover of `K` by the `fib (n+2)` free cells of side `2^(-n)`.
* `dimH_golden_ge_of`: if `2^j ≤ fib (s+2)` then `j/(s+1) ≤ dim_H K`.  The tree: blocks of `s+1`
  bits, each an even free word (`2y`, `y ∈ F s`), indexed by `j` bits of a path through an
  injection `(Fin j → Bool) ↪ F s`.  Even words concatenate freely (`free_concat`); two paths
  that first differ at bit `p` give points in different cells at depth `(s+1)(p/j + 1)`, so
  `TopHausdorff.free_separated` makes the decoding map Hölder of exponent `j/(s+1)`.
* `dimH_golden_ge`, `dimH_golden_eq`: letting `s → ∞` with `j = ⌊log₂ fib (s+2)⌋`.
* **`dimH_jointSet_lt_golden : dimH JointSet < dimH GoldenSet`.**
* `resonance`: `1/2 ∈ S` and `(x²)'(1/2) = 1`, so `log |f'(1/2)| = 0`; more generally every
  `2^(-k)` lies in `S` with `f'(2^(-k)) = 2^(1-k)` (`pow_half_mem_jointSet`, `deriv_sq_pow_half`).
  arXiv:2607.19813 (Jiang, Li, Li, Wu) proves `dim_B⁺ (f(E) ∩ E) < dim_H E` for homogeneous
  self-similar `E` when `log |f'(x)| / log ρ ∉ ℚ` at every `x ∈ E ∩ f⁻¹(E)` (abstract, read via
  search only).  `resonance` shows that hypothesis fails for `(K, x²)` whatever `ρ` is.

The lower bound is standard (it is the dimension of a subshift of finite type); it is here because
the drop has to be stated against `dim_H K` and not against the number `log₂ φ`.
-/

namespace NormalNumbers.BorelClass.GoldenDim

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare
open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.TopFloor
open scoped ENNReal NNReal
open MeasureTheory

/-- The golden-mean Cantor set: `x ∈ [0, 1)` with no `11` in base 2. -/
def GoldenSet : Set ℝ := {x | 0 ≤ x ∧ x < 1 ∧ FreeReal x}

theorem jointSet_subset_golden : JointSet ⊆ GoldenSet :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-! ## Fibonacci and the golden ratio -/

/-- `fib (n+1) ≤ φ^n`. -/
theorem fib_succ_le_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n := by
  rcases n with _ | n
  · simp
  have h := Real.goldenRatio_mul_fib_succ_add_fib (n + 1)
  have h0 : (0 : ℝ) ≤ Nat.fib (n + 1) := Nat.cast_nonneg _
  have hφ := Real.one_lt_goldenRatio
  rw [pow_succ] at h
  have : Real.goldenRatio * (Nat.fib (n + 1 + 1) : ℝ) ≤ Real.goldenRatio ^ (n + 1) * Real.goldenRatio := by
    linarith
  nlinarith

/-- `φ^n ≤ fib (n+2)`. -/
theorem pow_le_fib_add_two (n : ℕ) : Real.goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h := Real.fib_succ_sub_goldenConj_mul_fib (n + 1)
  have hψ : Real.goldenConj = 1 - Real.goldenRatio := Real.one_sub_goldenConj.symm
  have hmono : (Nat.fib (n + 1) : ℝ) ≤ Nat.fib (n + 2) := by
    exact_mod_cast Nat.fib_le_fib_succ
  have hφ := Real.one_lt_goldenRatio
  have h0 : (0 : ℝ) ≤ Nat.fib (n + 1) := Nat.cast_nonneg _
  rw [hψ, pow_succ] at h
  have : Real.goldenRatio ^ n * Real.goldenRatio ≤ Real.goldenRatio * Nat.fib (n + 2) := by
    nlinarith
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  nlinarith

/-! ## The upper bound -/

/-- **`dim_H K ≤ log₂ φ`.** -/
theorem dimH_golden_le : dimH GoldenSet ≤ ((Real.logb 2 Real.goldenRatio).toNNReal : ℝ≥0∞) := by
  have hd0 : 0 < Real.logb 2 Real.goldenRatio :=
    Real.logb_pos (by norm_num) Real.one_lt_goldenRatio
  set d : ℝ≥0 := (Real.logb 2 Real.goldenRatio).toNNReal with hd
  have hdr : (d : ℝ) = Real.logb 2 Real.goldenRatio := Real.coe_toNNReal _ hd0.le
  have h2d : (2 : ℝ) ^ (d : ℝ) = Real.goldenRatio := by
    rw [hdr]; exact Real.rpow_logb (by norm_num) (by norm_num) Real.goldenRatio_pos
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ?_
  let t : ∀ n : ℕ, (F n) → Set ℝ := fun n X =>
    Set.Icc ((X : ℕ) * (1 / 2 : ℝ) ^ n) (((X : ℕ) + 1) * (1 / 2 : ℝ) ^ n)
  have hdiam : ∀ n (X : F n), Metric.ediam (t n X) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n X
    rw [Real.ediam_Icc]
    congr 1
    ring
  have hr : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    simpa using this
  have hcover : ∀ n : ℕ, GoldenSet ⊆ ⋃ X : F n, t n X := by
    intro n x hx
    obtain ⟨hx0, hx1, hf⟩ := hx
    have hmem : ⌊(2 : ℝ) ^ n * x⌋₊ ∈ F n := by
      rw [mem_F]
      refine ⟨?_, free_floor hx0 hx1 hf n⟩
      rw [Nat.floor_lt (by positivity)]
      push_cast
      have : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
    refine Set.mem_iUnion.mpr ⟨⟨_, hmem⟩, ?_⟩
    have hfl : (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) ≤ 2 ^ n * x := Nat.floor_le (by positivity)
    have hfl' : (2 : ℝ) ^ n * x < (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have hp0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    constructor
    · show (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) * (1 / 2 : ℝ) ^ n ≤ x
      nlinarith
    · show x ≤ ((⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) + 1) * (1 / 2 : ℝ) ^ n
      nlinarith
  have key := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) GoldenSet (l := Filter.atTop)
    (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) hr t
    (Filter.Eventually.of_forall fun n X => (hdiam n X).le)
    (Filter.Eventually.of_forall hcover)
  refine key.trans ?_
  have hbound : ∀ n : ℕ, ∑ X : F n, Metric.ediam (t n X) ^ (d : ℝ) ≤ (2 : ℝ≥0∞) := by
    intro n
    have hterm : ∀ X : F n, Metric.ediam (t n X) ^ (d : ℝ)
        = ENNReal.ofReal ((Real.goldenRatio ^ n)⁻¹) := by
      intro X
      rw [hdiam, ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num), h2d, inv_pow]
    rw [Finset.sum_congr rfl (fun X _ => hterm X), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, card_F_eq]
    have hreal : (Nat.fib (n + 2) : ℝ) * (Real.goldenRatio ^ n)⁻¹ ≤ 2 := by
      have h1 := fib_succ_le_pow (n + 1)
      have hp : (0 : ℝ) < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
      rw [← div_eq_mul_inv, div_le_iff₀ hp]
      have h2 := Real.goldenRatio_lt_two
      rw [pow_succ] at h1
      nlinarith
    calc (Nat.fib (n + 2) : ℝ≥0∞) * ENNReal.ofReal ((Real.goldenRatio ^ n)⁻¹)
        = ENNReal.ofReal ((Nat.fib (n + 2) : ℝ) * (Real.goldenRatio ^ n)⁻¹) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hreal
      _ = 2 := by norm_num
  calc Filter.liminf (fun n : ℕ => ∑ X : F n, Metric.ediam (t n X) ^ (d : ℝ)) Filter.atTop
      ≤ Filter.liminf (fun _ : ℕ => (2 : ℝ≥0∞)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)
    _ = 2 := Filter.liminf_const _

/-! ## Concatenating free words -/

/-- An even free number followed by a free word of `b` bits is free. -/
theorem free_concat {Z w b : ℕ} (hZ : Free Z) (hZe : Z % 2 = 0) (hw : Free w) (hwb : w < 2 ^ b) :
    Free (2 ^ b * Z + w) := by
  rw [free_iff_testBit] at hZ hw ⊢
  intro i ⟨h1, h2⟩
  rw [Nat.testBit_two_pow_mul_add Z hwb] at h1 h2
  by_cases hi : i + 1 < b
  · have hib : i < b := by omega
    simp only [hi, hib, ite_true] at h1 h2
    exact hw i ⟨h1, h2⟩
  · by_cases hib : i < b
    · simp only [hi, hib, ite_true, ite_false] at h1 h2
      have e : i + 1 - b = 0 := by omega
      rw [e, Nat.testBit_zero] at h2
      simp [hZe] at h2
    · simp only [hi, hib, ite_false] at h1 h2
      have e : i + 1 - b = (i - b) + 1 := by omega
      rw [e] at h2
      exact hZ (i - b) ⟨h1, h2⟩

/-! ## A point from nested free cells -/

/-- `X / D = Q` as two inequalities. -/
private theorem div_bounds {X D Q : ℕ} (hD : 0 < D) (h : X / D = Q) :
    Q * D ≤ X ∧ X + 1 ≤ (Q + 1) * D := by
  subst h
  refine ⟨Nat.div_mul_le_self X D, ?_⟩
  have h1 := Nat.div_add_mod X D
  have h2 := Nat.mod_lt X hD
  nlinarith

/-- **Nested free cells determine an `11`-free real.** -/
theorem nested_point {m Z : ℕ → ℕ} (hm : StrictMono m) (hfree : ∀ k, Free (Z k))
    (hnest : ∀ k, Z (k + 1) / 2 ^ (m (k + 1) - m k) = Z k) :
    ∃ z : ℝ, 0 ≤ z ∧ (∀ k, ⌊(2 : ℝ) ^ m k * z⌋₊ = Z k) ∧ FreeReal z := by
  have hcmp : ∀ i k, (Z i : ℝ) / 2 ^ m i ≤ ((Z k : ℝ) + 1) / 2 ^ m k := by
    intro i k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total i k with hik | hki
    · have hd := TopGrow.nested_div hm hnest hik
      obtain ⟨hl, _⟩ := div_bounds (by positivity) hd
      have hle : m i ≤ m k := hm.monotone hik
      have e : (2 : ℝ) ^ m k = 2 ^ m i * 2 ^ (m k - m i) := by
        rw [← pow_add]; congr 1; omega
      have hl' : (Z i : ℝ) * 2 ^ (m k - m i) ≤ Z k := by exact_mod_cast hl
      have hp : (0 : ℝ) < 2 ^ m i := by positivity
      have hmul := mul_le_mul_of_nonneg_left hl' hp.le
      rw [e]
      nlinarith
    · have hd := TopGrow.nested_div hm hnest hki
      obtain ⟨_, hu⟩ := div_bounds (by positivity) hd
      have hle : m k ≤ m i := hm.monotone hki
      have e : (2 : ℝ) ^ m i = 2 ^ m k * 2 ^ (m i - m k) := by
        rw [← pow_add]; congr 1; omega
      have hu' : (Z i : ℝ) + 1 ≤ ((Z k : ℝ) + 1) * 2 ^ (m i - m k) := by
        exact_mod_cast hu
      have hp : (0 : ℝ) < 2 ^ m k := by positivity
      have hmul := mul_le_mul_of_nonneg_left hu' hp.le
      rw [e]
      nlinarith
  have hbdd : BddAbove (Set.range fun k => (Z k : ℝ) / 2 ^ m k) :=
    ⟨((Z 0 : ℝ) + 1) / 2 ^ m 0, by rintro _ ⟨i, rfl⟩; exact hcmp i 0⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ⨆ k, (Z k : ℝ) / 2 ^ m k := ⟨_, rfl⟩
  have hlo : ∀ k, (Z k : ℝ) ≤ 2 ^ m k * x := by
    intro k
    have h1 : (Z k : ℝ) / 2 ^ m k ≤ x := by rw [hx]; exact le_ciSup hbdd k
    have hp : (0 : ℝ) < 2 ^ m k := by positivity
    have := (div_le_iff₀ hp).mp h1
    linarith
  have hhi : ∀ k, 2 ^ m k * x ≤ (Z k : ℝ) + 1 := by
    intro k
    have h1 : x ≤ ((Z k : ℝ) + 1) / 2 ^ m k := by
      rw [hx]; exact ciSup_le (fun i => hcmp i k)
    have hp : (0 : ℝ) < 2 ^ m k := by positivity
    have := (le_div_iff₀ hp).mp h1
    linarith
  have hx0 : 0 ≤ x := by
    have h1 := hlo 0
    have hp : (0 : ℝ) < 2 ^ m 0 := by positivity
    have h0 : (0 : ℝ) ≤ Z 0 := Nat.cast_nonneg _
    by_contra hneg
    rw [not_le] at hneg
    have := mul_pos hp (neg_pos.mpr hneg)
    linarith
  obtain ⟨hfl, hfr⟩ := TopGrow.freeReal_of_nested hm hfree hnest hlo hhi
  exact ⟨x, hx0, hfl, hfr⟩

/-! ## The block tree -/

section Tree

variable {s j : ℕ}

/-- The `k`-th chunk of `j` bits of a path. -/
def chunk (j : ℕ) (β : ℕ → Bool) (k : ℕ) : Fin j → Bool := fun t => β (k * j + t)

/-- The `k`-th word: `2 y` with `y ∈ F s` the image of the `k`-th chunk. -/
def word (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) (k : ℕ) : ℕ := 2 * (ι (chunk j β k) : ℕ)

/-- The prefix of the point at depth `(s+1) k`. -/
def Zs (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (s + 1) * Zs ι β k + word ι β k

theorem word_lt (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) (k : ℕ) :
    word ι β k < 2 ^ (s + 1) := by
  have h := (mem_F.mp (ι (chunk j β k)).2).1
  unfold word
  rw [pow_succ]
  omega

theorem word_free (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) (k : ℕ) : Free (word ι β k) :=
  free_two_mul (mem_F.mp (ι (chunk j β k)).2).2

theorem Zs_even (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) : ∀ k, Zs ι β k % 2 = 0
  | 0 => rfl
  | k + 1 => by
    show (2 ^ (s + 1) * Zs ι β k + 2 * (ι (chunk j β k) : ℕ)) % 2 = 0
    rw [show 2 ^ (s + 1) * Zs ι β k + 2 * (ι (chunk j β k) : ℕ)
        = 2 * (2 ^ s * Zs ι β k + (ι (chunk j β k) : ℕ)) by ring]
    exact Nat.mul_mod_right 2 _

theorem Zs_free (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) : ∀ k, Free (Zs ι β k)
  | 0 => show Free 0 by decide
  | k + 1 => free_concat (Zs_free ι β k) (Zs_even ι β k) (word_free ι β k) (word_lt ι β k)

theorem Zs_nest (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) (k : ℕ) :
    Zs ι β (k + 1) / 2 ^ ((s + 1) * (k + 1) - (s + 1) * k) = Zs ι β k := by
  rw [show (s + 1) * (k + 1) - (s + 1) * k = s + 1 by rw [Nat.mul_succ]; omega]
  show (2 ^ (s + 1) * Zs ι β k + word ι β k) / 2 ^ (s + 1) = Zs ι β k
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (word_lt ι β k), add_zero]

theorem depth_mono (s : ℕ) : StrictMono fun k : ℕ => (s + 1) * k :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos s)

theorem exists_gpt (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) :
    ∃ z : ℝ, 0 ≤ z ∧ (∀ k, ⌊(2 : ℝ) ^ ((s + 1) * k) * z⌋₊ = Zs ι β k) ∧ FreeReal z :=
  nested_point (depth_mono s) (Zs_free ι β) (Zs_nest ι β)

/-- The point of a path. -/
noncomputable def gpt (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) : ℝ := (exists_gpt ι β).choose

theorem gpt_floor (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) (k : ℕ) :
    ⌊(2 : ℝ) ^ ((s + 1) * k) * gpt ι β⌋₊ = Zs ι β k :=
  (exists_gpt ι β).choose_spec.2.1 k

theorem gpt_mem (ι : (Fin j → Bool) ↪ F s) (β : ℕ → Bool) : gpt ι β ∈ GoldenSet := by
  obtain ⟨h0, hfl, hfr⟩ := (exists_gpt ι β).choose_spec
  refine ⟨h0, ?_, hfr⟩
  have h := hfl 0
  simp only [mul_zero, pow_zero, one_mul] at h
  exact (Nat.floor_eq_zero.mp (h.trans rfl))

theorem Zs_congr (ι : (Fin j → Bool) ↪ F s) {β β' : ℕ → Bool} :
    ∀ {k : ℕ}, (∀ i < k * j, β i = β' i) → Zs ι β k = Zs ι β' k
  | 0, _ => rfl
  | k + 1, h => by
    have hc : chunk j β k = chunk j β' k := by
      funext t
      unfold chunk
      exact h _ (by rw [Nat.succ_mul]; have := t.2; omega)
    show 2 ^ (s + 1) * Zs ι β k + word ι β k = 2 ^ (s + 1) * Zs ι β' k + word ι β' k
    rw [Zs_congr ι (k := k) (fun i hi => h i (by rw [Nat.succ_mul]; omega))]
    unfold word
    rw [hc]

/-- Paths that first differ at bit `p` have different prefixes at step `p / j + 1`. -/
theorem Zs_split (ι : (Fin j → Bool) ↪ F s) (hj : 0 < j) {β β' : ℕ → Bool} {p : ℕ}
    (hmin : ∀ i < p, β i = β' i) (hne : β p ≠ β' p) :
    Zs ι β (p / j + 1) ≠ Zs ι β' (p / j + 1) := by
  set q := p / j with hq
  have hqj : q * j ≤ p := Nat.div_mul_le_self p j
  have hZ : Zs ι β q = Zs ι β' q := Zs_congr ι (fun i hi => hmin i (by omega))
  have hc : chunk j β q ≠ chunk j β' q := by
    intro h
    have ht : p % j < j := Nat.mod_lt p hj
    have := congrFun h ⟨p % j, ht⟩
    unfold chunk at this
    have e : q * j + p % j = p := by rw [hq, mul_comm]; exact Nat.div_add_mod p j
    simp only at this
    rw [e] at this
    exact hne this
  have hw : word ι β q ≠ word ι β' q := by
    unfold word
    intro h
    have h' : (ι (chunk j β q) : ℕ) = ι (chunk j β' q) := by omega
    exact hc (ι.injective (Subtype.ext h'))
  intro h
  change 2 ^ (s + 1) * Zs ι β q + word ι β q = 2 ^ (s + 1) * Zs ι β' q + word ι β' q at h
  rw [hZ] at h
  exact hw (by omega)

/-- **Points of paths that first differ at bit `p` are more than `2^(-(s+1)(p/j+1)-2)` apart.** -/
theorem gpt_separated (ι : (Fin j → Bool) ↪ F s) (hj : 0 < j) {β β' : ℕ → Bool} {p : ℕ}
    (hmin : ∀ i < p, β i = β' i) (hne : β p ≠ β' p) :
    1 < (2 : ℝ) ^ ((s + 1) * (p / j + 1) + 2) * |gpt ι β - gpt ι β'| := by
  have hX := Zs_split ι hj hmin hne
  have e1 := gpt_floor ι β (p / j + 1)
  have e2 := gpt_floor ι β' (p / j + 1)
  generalize (s + 1) * (p / j + 1) = D at e1 e2 ⊢
  obtain ⟨h0, -, hf⟩ := gpt_mem ι β
  obtain ⟨h0', -, hf'⟩ := gpt_mem ι β'
  rcases lt_or_gt_of_ne hX with hlt | hlt
  · have hs := TopHausdorff.free_separated h0' hf D (by rw [e1, e2]; exact hlt)
    have : gpt ι β' - gpt ι β ≤ |gpt ι β - gpt ι β'| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (0 : ℝ) < 2 ^ (D + 2) := by positivity
    nlinarith
  · have hs := TopHausdorff.free_separated h0 hf' D (by rw [e1, e2]; exact hlt)
    have : gpt ι β - gpt ι β' ≤ |gpt ι β - gpt ι β'| := le_abs_self _
    have h2 : (0 : ℝ) < 2 ^ (D + 2) := by positivity
    nlinarith

theorem gpt_injective (ι : (Fin j → Bool) ↪ F s) (hj : 0 < j) : Function.Injective (gpt ι) := by
  intro β β' h
  by_contra hne
  obtain ⟨i, hmin, hi⟩ := TopHausdorff.exists_first_diff hne
  have := gpt_separated ι hj hmin hi
  rw [h, sub_self, abs_zero, mul_zero] at this
  exact absurd this (by norm_num)

open Classical in
/-- The inverse of `gpt` followed by the binary code (and `0` off the range). -/
noncomputable def gdecode (ι : (Fin j → Bool) ↪ F s) (x : ℝ) : ℝ :=
  if h : x ∈ Set.range (gpt ι) then TopHausdorff.code h.choose else 0

theorem gdecode_gpt (ι : (Fin j → Bool) ↪ F s) (hj : 0 < j) (β : ℕ → Bool) :
    gdecode ι (gpt ι β) = TopHausdorff.code β := by
  have hmem : gpt ι β ∈ Set.range (gpt ι) := ⟨β, rfl⟩
  unfold gdecode
  split_ifs
  exact congrArg TopHausdorff.code (gpt_injective ι hj hmem.choose_spec)

/-- The real inequality behind the Hölder bound. -/
theorem gholder_real (s j q : ℕ) {a : ℝ} (ha : 1 < (2 : ℝ) ^ ((s + 1) * (q + 1) + 2) * a) :
    ((2 : ℝ) ^ (q * j))⁻¹ ≤ 2 ^ (3 * j) * a ^ (((j : ℝ≥0) / (s + 1 : ℝ≥0) : ℝ≥0) : ℝ) := by
  set D : ℕ := (s + 1) * (q + 1) + 2 with hD
  have hP : (0 : ℝ) < 2 ^ D := by positivity
  have ha0 : 0 < a := by
    by_contra hcon
    push Not at hcon
    nlinarith
  set r : ℝ := (((j : ℝ≥0) / (s + 1 : ℝ≥0) : ℝ≥0) : ℝ) with hr
  have hr' : r = (j : ℝ) / ((s : ℝ) + 1) := by rw [hr]; push_cast; ring
  have hr0 : 0 ≤ r := by rw [hr']; positivity
  have hlow : ((2 : ℝ) ^ D)⁻¹ ≤ a := by
    rw [inv_le_iff_one_le_mul₀' hP]; linarith
  have h1 : (((2 : ℝ) ^ D)⁻¹) ^ r ≤ a ^ r := Real.rpow_le_rpow (by positivity) hlow hr0
  have h2 : (((2 : ℝ) ^ D)⁻¹) ^ r = (2 : ℝ) ^ (-((D : ℝ) * r)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_neg (by norm_num)]
  have hexp : (D : ℝ) * r ≤ (q : ℝ) * j + 3 * j := by
    rw [hr', hD]
    push_cast
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hs1]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    nlinarith
  have h3 : (2 : ℝ) ^ (-((q : ℝ) * j + 3 * j)) ≤ (2 : ℝ) ^ (-((D : ℝ) * r)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : ((2 : ℝ) ^ (q * j))⁻¹ = 2 ^ (3 * j) * (2 : ℝ) ^ (-((q : ℝ) * j + 3 * j)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num)]
    have e1 : (2 : ℝ) ^ ((q : ℝ) * j) = 2 ^ (q * j) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    have e2 : (2 : ℝ) ^ (3 * (j : ℝ)) = 2 ^ (3 * j) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [e1, e2]
    have : (0 : ℝ) < 2 ^ (3 * j) := by positivity
    field_simp
  rw [h4]
  have h5 : (0 : ℝ) < 2 ^ (3 * j) := by positivity
  have := le_trans h3 (h2 ▸ h1)
  exact mul_le_mul_of_nonneg_left this h5.le

/-- **The decoding map is Hölder of exponent `j/(s+1)` on the tree.** -/
theorem gdecode_holder (ι : (Fin j → Bool) ↪ F s) (hj : 0 < j) :
    HolderOnWith ((2 : ℝ≥0) ^ (3 * j)) ((j : ℝ≥0) / (s + 1 : ℝ≥0)) (gdecode ι) (Set.range (gpt ι)) := by
  rintro _ ⟨β, rfl⟩ _ ⟨β', rfl⟩
  rw [gdecode_gpt ι hj, gdecode_gpt ι hj]
  by_cases hbb : β = β'
  · subst hbb; simp
  obtain ⟨p, hmin, hp⟩ := TopHausdorff.exists_first_diff hbb
  have h1 := TopHausdorff.code_close hmin
  have hqj : p / j * j ≤ p := Nat.div_mul_le_self p j
  have h1' : ((2 : ℝ) ^ p)⁻¹ ≤ ((2 : ℝ) ^ (p / j * j))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hqj)
  have h2 := gholder_real s j (p / j) (gpt_separated ι hj hmin hp)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    show (((2 : ℝ≥0) ^ (3 * j) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 ^ (3 * j)) by
      rw [ENNReal.ofReal_pow (by norm_num)]; push_cast; norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h1.trans (h1'.trans h2))

end Tree

/-! ## The lower bound -/

/-- **`j/(s+1) ≤ dim_H K` whenever `2^j ≤ fib (s+2)`.** -/
theorem dimH_golden_ge_of (s j : ℕ) (hj : 2 ^ j ≤ Nat.fib (s + 2)) :
    (((j : ℝ≥0) / (s + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ dimH GoldenSet := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hcard : Fintype.card (Fin j → Bool) ≤ Fintype.card (F s) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, card_F_eq]
    exact hj
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  set r : ℝ≥0 := (j : ℝ≥0) / (s + 1 : ℝ≥0) with hr
  have hr0 : 0 < r := by
    rw [hr]; exact div_pos (by exact_mod_cast hj0) (by positivity)
  have h1 : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩)]
    simp
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ gdecode ι '' Set.range (gpt ι) := by
    intro y hy
    obtain ⟨β, -, rfl⟩ := TopHausdorff.code_surjOn hy
    exact ⟨gpt ι β, ⟨β, rfl⟩, gdecode_gpt ι hj0 β⟩
  have h2 : (1 : ℝ≥0∞) ≤ dimH (Set.range (gpt ι)) / (r : ℝ≥0∞) := by
    rw [← h1]
    exact (dimH_mono hsub).trans ((gdecode_holder ι hj0).dimH_image_le hr0)
  have h3 : (r : ℝ≥0∞) ≤ dimH (Set.range (gpt ι)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr0.ne')) (Or.inl ENNReal.coe_ne_top),
      one_mul] at h2
    exact h2
  refine h3.trans (dimH_mono ?_)
  rintro _ ⟨β, rfl⟩
  exact gpt_mem ι β

/-- **`dim_H K ≥ log₂ φ`.** -/
theorem dimH_golden_ge : ((Real.logb 2 Real.goldenRatio).toNNReal : ℝ≥0∞) ≤ dimH GoldenSet := by
  set ℓ := Real.logb 2 Real.goldenRatio with hℓ
  have hℓ0 : 0 < ℓ := Real.logb_pos (by norm_num) Real.one_lt_goldenRatio
  refine le_of_forall_lt (fun c hc => ?_)
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  obtain ⟨d, rfl⟩ : ∃ d : ℝ≥0, c = d := ⟨c.toNNReal, (ENNReal.coe_toNNReal hctop).symm⟩
  have hd : (d : ℝ) < ℓ := by
    rw [ENNReal.coe_lt_coe] at hc
    have := (Real.lt_toNNReal_iff_coe_lt).mp hc
    exact this
  obtain ⟨s, hs⟩ := exists_nat_gt (2 / (ℓ - d))
  have hfib : 0 < Nat.fib (s + 2) := Nat.fib_pos.mpr (by omega)
  set j := Nat.log 2 (Nat.fib (s + 2)) with hjdef
  have hj : 2 ^ j ≤ Nat.fib (s + 2) := Nat.pow_log_le_self 2 hfib.ne'
  have hj1 : Nat.fib (s + 2) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine lt_of_lt_of_le ?_ (dimH_golden_ge_of s j hj)
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast
  -- `s ℓ < j + 1`
  have hsl : (s : ℝ) * ℓ < j + 1 := by
    have h1 := pow_le_fib_add_two s
    have h2 : (Nat.fib (s + 2) : ℝ) < 2 ^ (j + 1) := by exact_mod_cast hj1
    have h3 : Real.goldenRatio ^ s < (2 : ℝ) ^ (j + 1) := lt_of_le_of_lt h1 h2
    have h4 := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos Real.goldenRatio_pos s) h3
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h4
    push_cast at h4
    linarith
  have hℓd : 0 < ℓ - d := by linarith
  have hs' : 2 < (s : ℝ) * (ℓ - d) := by
    rw [div_lt_iff₀ hℓd] at hs; linarith
  have hℓ1 : ℓ < 1 := by
    rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos, Real.rpow_one]
    exact Real.goldenRatio_lt_two
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hs1]
  have hd0 : (0 : ℝ) ≤ d := d.2
  nlinarith

/-- **`dim_H K = log₂ φ`** for the golden-mean Cantor set `K`. -/
@[blueprint (title := "The golden-mean Cantor set (no 11 in base 2) has Hausdorff dimension log2 phi")]
theorem dimH_golden_eq : dimH GoldenSet = ((Real.logb 2 Real.goldenRatio).toNNReal : ℝ≥0∞) :=
  le_antisymm dimH_golden_le dimH_golden_ge

/-- **The dimension drop: `dim_H {x ∈ K : x² ∈ K} < dim_H K`.**  Kernel-checked modulo the nine
`TopCert` certificates (through `TopHausdorff.dimH_jointSet_le`). -/
@[blueprint (title := "Dimension drop: dim_H {x in K : x^2 in K} < dim_H K for the golden-mean set K")]
theorem dimH_jointSet_lt_golden : dimH JointSet < dimH GoldenSet := by
  rw [dimH_golden_eq]
  refine lt_of_le_of_lt TopHausdorff.dimH_jointSet_le ?_
  rw [ENNReal.coe_lt_coe]
  exact (Real.toNNReal_lt_toNNReal_iff (Real.logb_pos (by norm_num) Real.one_lt_goldenRatio)).mpr
    TopHausdorff.logb_eight_fifths_lt_logb_golden

/-! ## The resonance -/

/-- Every `2^(-k)`, `k ≥ 1`, lies in `S = {x ∈ K : x² ∈ K}`. -/
theorem pow_half_mem_jointSet (k : ℕ) (hk : 1 ≤ k) : (1 / 2 : ℝ) ^ k ∈ JointSet := by
  refine ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega),
    freeReal_half_pow k hk, ?_⟩
  rw [← pow_mul]
  exact freeReal_half_pow (k * 2) (by omega)

/-- `(x²)'` at `2^(-k)` is `2^(1-k)`. -/
theorem deriv_sq_pow_half (k : ℕ) :
    deriv (fun x : ℝ => x ^ 2) ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ k := by
  have h : ∀ y : ℝ, deriv (fun x : ℝ => x ^ 2) y = 2 * y := fun y => by simp
  rw [h, pow_succ]
  ring

/-- **The resonance.**  `1/2 ∈ S` and `(x²)' = 1` there, so `log |f'(1/2)| = 0` and
`log |f'(1/2)| / log ρ ∈ ℚ` for every `ρ`: the non-resonance hypothesis of arXiv:2607.19813
fails for `(K, x²)`, while `dimH_jointSet_lt_golden` holds. -/
@[blueprint (title := "Resonance: 1/2 is in {x in K : x^2 in K} and (x^2)'(1/2) = 1")]
theorem resonance : (1 / 2 : ℝ) ∈ JointSet ∧ deriv (fun x : ℝ => x ^ 2) (1 / 2) = 1 ∧
    Real.log |deriv (fun x : ℝ => x ^ 2) (1 / 2)| = 0 := by
  have hd : deriv (fun x : ℝ => x ^ 2) (1 / 2) = 1 := by simp
  exact ⟨half_mem_jointSet, hd, by rw [hd, abs_one, Real.log_one]⟩

end NormalNumbers.BorelClass.GoldenDim
