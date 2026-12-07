/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PolyOnes

/-!
# `OnesTransfer.BBCPOnes`, proved 🧮

`OnesTransfer.BBCPOnes` was a cited hypothesis (Bailey-Borwein-Crandall-Pomerance, J. Théor.
Nombres Bordeaux 16 (2004), Theorem 7.1, weakened): an irrational `ξ ∈ (0, 1)` that is a root
of a nonzero rational polynomial of degree `≤ d` has `c N^(1/d) ≤ onesCount ξ N` for all large
`N`.  Here it is a theorem, from `PolyOnes.poly_ones` applied to the minimal polynomial of `ξ`
with denominators cleared.

* `minpoly_data`: the minimal polynomial `q` of `ξ` over `ℚ` is monic of degree `D ∈ [2, d]` and
  has no rational root (irreducible, degree `≥ 2`).
* `cleared`: integer coefficients `cf` with `cf D > 0`, `Σ cf j ξ^j = 0` and no rational root.
* `pow_bound_to_rpow`: `N ≤ K (S+1)^d` for every `N` gives `c N^(1/d) ≤ S` eventually.
* **`bbcpOnes`** : `BBCPOnes`.
* Corollaries with the hypothesis dropped: `ones_lower'`, `algebraic_ones_sum'`,
  `algebraic_ones_fixed'`.
* **`algebraic_pair`**: `Ω(N^(1/d))` starts of `11` in `x` or `3x` for every irrational
  algebraic `x` of degree `≤ d` (generalizes `QuadraticOnes.quadratic_pair_sqrt`).

Weight.  This removes a literature citation from the `OnesTransfer` chain: the BBCP bound is now
kernel-checked, by an elementary argument.  The bound itself is classical, not new.
-/

namespace NormalNumbers.SqrtTwoRoutes.BBCPProof

open NormalNumbers TriplePin TwoFrequency WindowedBlock EightBridge OnesTransfer QuadraticOnes
  PolyCarry PolyOnes Polynomial ChangeTransfer
open NormalNumbers.SqrtTwoRoutes.PairSqrtCount (hits ones3 ones_le_two_hits)
open scoped Classical

/-- From `N ≤ K (S N + 1)^d` for every `N` (`d ≥ 1`) to `c N^(1/d) ≤ S N` eventually. -/
theorem pow_bound_to_rpow {f : ℕ → ℕ} {d K : ℕ} (hd : 1 ≤ d) (H : ∀ N, N ≤ K * (f N + 1) ^ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ f N := by
  set K' : ℕ := K + 1
  have hK' : (0 : ℝ) < K' := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set r : ℝ := (K' : ℝ) ^ ((1 : ℝ) / d)
  have hr : 0 < r := Real.rpow_pos_of_pos hK' _
  refine ⟨1 / (2 * r), by positivity, K' + 1, fun N hN => ?_⟩
  have h1 : N ≤ K' * (f N + 1) ^ d :=
    (H N).trans (Nat.mul_le_mul_right _ (by omega))
  -- `f N ≥ 1`
  have hf : 1 ≤ f N := by
    by_contra hc; push Not at hc
    have : f N = 0 := by omega
    rw [this] at h1; simp at h1; omega
  -- `N^(1/d) ≤ r (f N + 1)`
  have h2 : (N : ℝ) ^ ((1 : ℝ) / d) ≤ r * ((f N : ℝ) + 1) := by
    have hcast : (N : ℝ) ≤ (K' : ℝ) * ((f N : ℝ) + 1) ^ d := by exact_mod_cast h1
    have hm := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ 1 / d)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hm
    rw [show (((f N : ℝ) + 1) ^ d) ^ ((1 : ℝ) / d) = (f N : ℝ) + 1 by
      rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hm
    exact hm
  have h3 : (f N : ℝ) + 1 ≤ 2 * f N := by
    have : (1 : ℝ) ≤ f N := by exact_mod_cast hf
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- The minimal polynomial of an irrational algebraic `ξ`: monic, degree in `[2, d]`, no rational
root. -/
theorem minpoly_data {ξ : ℝ} (hirr : Irrational ξ) {d : ℕ} {p : ℚ[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ d) (hroot : aeval ξ p = 0) :
    (minpoly ℚ ξ).Monic ∧ 2 ≤ (minpoly ℚ ξ).natDegree ∧ (minpoly ℚ ξ).natDegree ≤ d ∧
      aeval ξ (minpoly ℚ ξ) = 0 ∧ ∀ r : ℚ, (minpoly ℚ ξ).eval r ≠ 0 := by
  have hint : IsIntegral ℚ ξ := (show IsAlgebraic ℚ ξ from ⟨p, hp, hroot⟩).isIntegral
  set q := minpoly ℚ ξ
  have hmon : q.Monic := minpoly.monic hint
  have hirrq : Irreducible q := minpoly.irreducible hint
  have hq0 : aeval ξ q = 0 := minpoly.aeval ℚ ξ
  have hdvd : q ∣ p := minpoly.dvd ℚ ξ hroot
  have hle : q.natDegree ≤ d := (natDegree_le_of_dvd hdvd hp).trans hd
  have hpos : 0 < q.natDegree := minpoly.natDegree_pos hint
  have h2 : 2 ≤ q.natDegree := by
    by_contra hc
    have h1 : q.natDegree = 1 := by omega
    apply hirr
    refine ⟨-q.coeff 0, ?_⟩
    have := aeval_eq_sum_range (p := q) ξ
    rw [hq0, h1] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Rat.smul_def, mul_one] at this
    have hc1 : q.coeff 1 = 1 := by
      have := hmon.coeff_natDegree; rwa [h1] at this
    rw [hc1] at this; push_cast at this ⊢; linarith
  refine ⟨hmon, h2, hle, hq0, fun r hr => ?_⟩
  have := degree_eq_one_of_irreducible_of_root hirrq hr
  rw [degree_eq_natDegree hmon.ne_zero] at this
  have : q.natDegree = 1 := by exact_mod_cast this
  omega

/-- Clearing denominators of a monic rational polynomial. -/
theorem cleared (q : ℚ[X]) (hmon : q.Monic) :
    ∃ (cf : ℕ → ℤ) (den : ℕ), 0 < den ∧ cf q.natDegree = den ∧
      ∀ j ≤ q.natDegree, (cf j : ℝ) = (q.coeff j : ℝ) * den := by
  set D := q.natDegree
  set den : ℕ := ∏ j ∈ Finset.range (D + 1), (q.coeff j).den
  have hden : 0 < den := Finset.prod_pos fun j _ => (q.coeff j).den_pos
  have hdvd : ∀ j ≤ D, (q.coeff j).den ∣ den := fun j hj =>
    Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
  refine ⟨fun j => (q.coeff j).num * ((den / (q.coeff j).den : ℕ) : ℤ), den, hden, ?_, ?_⟩
  · simp only
    rw [show q.coeff D = 1 from hmon.coeff_natDegree]
    simp
  · intro j hj
    simp only
    have h1 := Nat.mul_div_cancel' (hdvd j hj)
    have hdj : ((q.coeff j).den : ℝ) ≠ 0 := by exact_mod_cast (q.coeff j).den_nz
    have h2 : (den : ℝ) = (q.coeff j).den * ((den / (q.coeff j).den : ℕ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def, h2]
    field_simp

/-- **`BBCPOnes` is a theorem.** -/
theorem bbcpOnes : BBCPOnes := by
  intro ξ h0 h1 hirr d p hp hd hroot
  obtain ⟨hmon, hD2, hDd, hq0, hnrq⟩ := minpoly_data hirr hp hd hroot
  set q := minpoly ℚ ξ
  obtain ⟨cf, den, hden, hlead, hcf⟩ := cleared q hmon
  set D := q.natDegree
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hsum : ∀ x : ℝ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * x ^ j =
      den * ∑ j ∈ Finset.range (D + 1), (q.coeff j : ℝ) * x ^ j := by
    intro x
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
    rw [hcf j (by have := Finset.mem_range.1 hj; omega)]; ring
  have hpoly : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * ξ ^ j = 0 := by
    rw [hsum]
    have := aeval_eq_sum_range (p := q) ξ
    simp only [Rat.smul_def] at this
    rw [← this, hq0, mul_zero]
  have hnr : ∀ r : ℚ, ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * (r : ℝ) ^ j ≠ 0 := by
    intro r hr
    rw [hsum] at hr
    have h2 : ∑ j ∈ Finset.range (D + 1), (q.coeff j : ℝ) * (r : ℝ) ^ j = 0 :=
      (mul_eq_zero.1 hr).resolve_left hdenR.ne'
    apply hnrq r
    rw [eval_eq_sum_range]
    exact_mod_cast h2
  have ha : 0 < cf D := by rw [hlead]; exact_mod_cast hden
  obtain ⟨K, hK⟩ := poly_ones h0.le h1 hD2 hpoly hnr ha
  have hd1 : 1 ≤ d := by omega
  refine pow_bound_to_rpow (K := K) hd1 fun N => (hK N).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hDd)

/-! ## The `OnesTransfer` corollaries, unconditional -/

/-- `OnesTransfer.ones_lower` without the hypothesis. -/
theorem ones_lower' (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ} {p : ℚ[X]}
    (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ onesCount ((cH k : ℝ) * x) N :=
  ones_lower bbcpOnes k hx hp hpd hpx

/-- **`OnesTransfer.algebraic_ones_sum`, unconditional**: for irrational `x`, a root of a
nonzero rational polynomial of degree `≤ d`, eventually
`c T^(1/d) ≤ Σ_{o ∈ menu} occCount (o x) (ones k) (T + C)`. -/
theorem algebraic_ones_sum' (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ}
    {p : ℚ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c * (T : ℝ) ^ ((1 : ℝ) / d) ≤
        ∑ o ∈ menu k, (ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) : ℝ) :=
  algebraic_ones_sum bbcpOnes k hx hp hpd hpx

/-- **`OnesTransfer.algebraic_ones_fixed`, unconditional**: one fixed odd `o < 3 · 2^k` has
`c T^(1/d) ≤ occCount (o x) (ones k) (T + C)` for arbitrarily large `T`. -/
theorem algebraic_ones_fixed' (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ}
    {p : ℚ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ o ∈ menu k, ∀ T₀ : ℕ, ∃ T ≥ T₀,
      c * (T : ℝ) ^ ((1 : ℝ) / d) ≤ ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) :=
  algebraic_ones_fixed bbcpOnes k hx hp hpd hpx

/-! ## The fixed pair `{x, 3x}`, every degree -/

/-- **`Ω(N^(1/d))` starts of `11` in `x` or `3x` for every irrational algebraic `x`** (root of a
nonzero rational polynomial of degree `≤ d`; either conjugate, any degree).  Generalizes
`QuadraticOnes.quadratic_pair_sqrt`.  Nothing is said about `11` in `x` alone. -/
theorem algebraic_pair {x : ℝ} (hx : Irrational x) {d : ℕ} {p : ℚ[X]} (hp : p ≠ 0)
    (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * (N : ℝ) ^ ((1 : ℝ) / d) ≤ hits x N := by
  obtain ⟨-, hD2, hDd, -, -⟩ := minpoly_data hx hp hpd hpx
  have hd : 2 ≤ d := hD2.trans hDd
  obtain ⟨q, hq, hqd, hqx⟩ := poly_fract 3 (by norm_num) hp hpd hpx
  simp only [Nat.cast_ofNat] at hqx
  have hz : Irrational (3 * x) := by
    have := hx.natCast_mul (m := 3) (by norm_num); simpa using this
  have hξ : Irrational (Int.fract (3 * x)) := by rw [Int.fract]; exact hz.sub_intCast _
  have hξ0 : 0 < Int.fract (3 * x) := by
    rcases (Int.fract_nonneg (3 * x)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hξ; exact ⟨0, by rw [← h]; simp⟩
  obtain ⟨c, hc, N₀, H⟩ := bbcpOnes _ hξ0 (Int.fract_lt_one _) hξ d q hq hqd hqx
  refine ⟨c / 4, by positivity, max N₀ ⌈(4 / c) ^ d⌉₊, fun N hN => ?_⟩
  have h1 := H N (le_of_max_le_left hN)
  rw [onesCount_fract] at h1
  have hhits : onesCount (3 * x) N ≤ 2 * hits x N + 2 := by
    rw [← QuadraticPair.ones3_eq]; exact ones_le_two_hits x N
  have hhitsR : (onesCount (3 * x) N : ℝ) ≤ 2 * (hits x N : ℝ) + 2 := by exact_mod_cast hhits
  have hd0 : d ≠ 0 := by omega
  have hbig : 4 / c ≤ (N : ℝ) ^ ((1 : ℝ) / d) := by
    have hN' : (4 / c) ^ d ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_right hN)
    have hm := Real.rpow_le_rpow (by positivity) hN' (by positivity : (0 : ℝ) ≤ 1 / d)
    rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) hd0, ← one_div] at hm
  have h4 : 4 ≤ c * (N : ℝ) ^ ((1 : ℝ) / d) := by
    have := mul_le_mul_of_nonneg_left hbig hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have e : c / 4 * (N : ℝ) ^ ((1 : ℝ) / d) = c * (N : ℝ) ^ ((1 : ℝ) / d) / 4 := by ring
  rw [e]
  linarith

end NormalNumbers.SqrtTwoRoutes.BBCPProof
