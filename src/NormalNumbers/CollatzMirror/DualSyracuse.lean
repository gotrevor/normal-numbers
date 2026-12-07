/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierTwistNormal
import NormalNumbers.CollatzMirror.MeasureWeyl
import NormalNumbers.CollatzMirror.FiniteWeyl

/-!
# The dual Syracuse residue: Fourier decay and renewal-time equidistribution on integers

Lane G, review lap 15.

`Mirror.mirror_digits`: at the renewal time `A_n = a₀ + ⋯ + a_{n-1}` the base-2 shift of the
mirror sits in the cell of width `3^{-(n+1)}` indexed by the dual orbit residue
`dualOrbit a n mod 3^(n+1)`, where `K₀ = 1`, `K_{n+1} = 3·2^{a_n}K_n + 1`.  For i.i.d. geometric
valuations (`P(a) = 2^{-a}`, `a ≥ 1`) the characteristic function of `K_n/3^{n+1}` is

    φ_n(c) = E e(c K_n / 3^{n+1}),   φ_0(c) = e(c/3),
    φ_{n+1}(c) = e(c/3^{n+2}) Σ_{a≥1} 2^{-a} φ_n(c 2^a)

(`dualChar`; the newest valuation `a_n` multiplies the old residue and is independent of it).

**The estimate (`exists_norm_dualChar_le`).**  Grouping two steps by the total gap
`b = a + a'` gives
`φ_{n+2}(c) = e(c/3^{n+3}) Σ_b 2^{-b} (Σ_{0<a<b} e(c 2^a/3^{n+2})) φ_n(c 2^b)`: the inner sum is
the lane's free sum at level `n + 2`, and with `n + 2 = 2t + 1` this is the recursion of the
cosine walk `cosW c t m` (`FourierCosWalk`), whose decay `cosW ≤ C/t²` holds with one `C` for
every unit twist (`FourierTwistNormal.exists_uniform_cosW`, from `deepDecay`).  So
`‖φ_n(c)‖ ≤ C'/(n+1)²` for every `3 ∤ c`: Tao's Proposition 1.17 for the dual Syracuse variable
(multiplier `2` in place of `2⁻¹`), with a polynomial rate.

**On integers.**  For an odd `N` the valuations `vals N` are the Syracuse valuations, and exactly
`2^{K-1-Σw}` odd `N < 2^K` start with a word `w` (`MirrorMeasure.card_odd_vals_prefix`, Terras).
So the empirical characteristic function of `dualOrbit (vals N) n / 3^{n+1}` over odd `N < 2^K`
converges to `φ_n(c)` (`tendsto_avg_dualOrbit`), and the renewal-time base-2 shifts of integer
mirrors equidistribute (`collatz_renewal_equidist`).

Numerics: `experiments/collatz_mirror/dual_char_probe.py` (control: brute force over words agrees
with the recursion to `2e-14`); `sup_{3∤c} |φ_n(c)|` is `0.577, 0.356, 0.254, 0.154, 0.107, 0.069,
0.055, 0.036, 0.025, 0.020` for `n = 1, …, 10`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset Filter Topology
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **The dual Syracuse characteristic function** `φ_n(c) = E e(c·dualOrbit a n / 3^{n+1})` for
i.i.d. geometric valuations, by the recursion on the newest valuation (letter `a + 1 ≥ 1` has
probability `2^{-(a+1)}`). -/
noncomputable def dualChar : ℕ → ℕ → ℂ
  | 0, c => ex ((c : ℝ) / 3)
  | n + 1, c => ex ((c : ℝ) / 3 ^ (n + 2)) *
      ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * dualChar n (c * 2 ^ (a + 1))

/-- The valuation sequence of a word `w : Fin n → ℕ` (letters `w i + 1`), padded with `1`s. -/
def wordSeq {n : ℕ} (w : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then w ⟨i, h⟩ + 1 else 1

/-! ### Bounds and the two-step pairing -/

theorem summable_half_pow_succ : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) :=
  (summable_nat_add_iff 1).mpr summable_geometric_two

theorem tsum_half_pow_succ : ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) = 1 := by
  have : ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) = (1 / 2) * ∑' a : ℕ, (1 / 2 : ℝ) ^ a := by
    rw [← tsum_mul_left]
    congr 1
    funext a
    ring
  rw [this, tsum_geometric_two]
  norm_num

theorem tsum_half_pow_succ_complex : ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) tsum_half_pow_succ
  simp only [Complex.ofReal_tsum] at h
  push_cast at h
  exact h

theorem norm_half_complex : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num

theorem norm_tsum_half_pow_mul_le {f : ℕ → ℂ} {B : ℝ} (hf : ∀ a, ‖f a‖ ≤ B) :
    ‖∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * f a‖ ≤ B := by
  have hS : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * B) :=
    summable_half_pow_succ.mul_right B
  have hle : ∀ a, ‖(1 / 2 : ℂ) ^ (a + 1) * f a‖ ≤ (1 / 2 : ℝ) ^ (a + 1) * B := by
    intro a
    rw [norm_mul, norm_pow, norm_half_complex]
    gcongr
    exact hf a
  calc ‖∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * f a‖
      ≤ ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * B := tsum_of_norm_bounded hS.hasSum hle
    _ = B := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul]

theorem dualChar_zero (c : ℕ) : dualChar 0 c = ex ((c : ℝ) / 3) := by rw [dualChar]

theorem dualChar_succ (n c : ℕ) : dualChar (n + 1) c = ex ((c : ℝ) / 3 ^ (n + 2)) *
    ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * dualChar n (c * 2 ^ (a + 1)) := by rw [dualChar]

theorem norm_dualChar_le_one : ∀ n c : ℕ, ‖dualChar n c‖ ≤ 1 := by
  intro n
  induction n with
  | zero => intro c; rw [dualChar_zero, norm_ex]
  | succ n ih =>
    intro c
    rw [dualChar_succ, norm_mul, norm_ex, one_mul]
    exact norm_tsum_half_pow_mul_le (fun a => ih _)

/-- **The pairing rearrangement.**  Two geometric steps grouped by the total gap `b`: the first
step's phases form the free sum over the gap. -/
theorem pair_tsum_eq (L c m : ℕ) {g : ℕ → ℂ} (hg : ∀ b, ‖g b‖ ≤ 1) :
    ∑' x : ℕ, (1 / 2 : ℂ) ^ (x + 1) * (ex (((c * 2 ^ (m + (x + 1)) : ℕ) : ℝ) / 3 ^ L) *
      ∑' y : ℕ, (1 / 2 : ℂ) ^ (y + 1) * g (x + y + 2)) =
    ∑' b : ℕ, (1 / 2 : ℂ) ^ b * freeSum c L m (m + b) * g b := by
  set T : ℕ × ℕ → ℂ := fun p => (1 / 2 : ℂ) ^ (p.1 + 1) *
    (ex (((c * 2 ^ (m + (p.1 + 1)) : ℕ) : ℝ) / 3 ^ L) * ((1 / 2 : ℂ) ^ (p.2 + 1) *
      g (p.1 + p.2 + 2))) with hTdef
  have hTn : ∀ p : ℕ × ℕ, ‖T p‖ ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by
    intro p
    simp only [hTdef, norm_mul, norm_pow, norm_half_complex, norm_ex, one_mul]
    have := hg (p.1 + p.2 + 2)
    calc (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * ‖g (p.1 + p.2 + 2)‖)
        ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * 1) := by gcongr
      _ = _ := by ring
  have hTs : Summable T := by
    refine Summable.of_norm_bounded ?_ hTn
    exact Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half_pow_succ summable_half_pow_succ
      (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
      (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
  have hL : ∑' x : ℕ, (1 / 2 : ℂ) ^ (x + 1) * (ex (((c * 2 ^ (m + (x + 1)) : ℕ) : ℝ) / 3 ^ L) *
      ∑' y : ℕ, (1 / 2 : ℂ) ^ (y + 1) * g (x + y + 2)) = ∑' p, T p := by
    rw [hTs.tsum_prod' (fun x => hTs.prod_factor x)]
    congr 1
    funext x
    simp only [hTdef]
    rw [← tsum_mul_left, ← tsum_mul_left]
  rw [hL]
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hTs.hasSum
  have h2' := h.sigma (fun n => hasSum_fintype _)
  have h3 : HasSum (fun s : ℕ => (1 / 2 : ℂ) ^ (s + 2) * freeSum c L m (m + (s + 2)) * g (s + 2))
      (∑' p, T p) := by
    convert h2' using 1
    funext s
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal s) T]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => T (x, y)) s]
    have hfree : freeSum c L m (m + (s + 2)) =
        ∑ x ∈ range (s + 1), ex (((c * 2 ^ (m + (x + 1)) : ℕ) : ℝ) / 3 ^ L) := by
      unfold freeSum
      rw [show Ioo m (m + (s + 2)) = Ico (m + 1) (m + 1 + (s + 1)) by
        ext x; simp only [mem_Ioo, mem_Ico]; omega]
      rw [Finset.sum_Ico_eq_sum_range]
      rw [show m + 1 + (s + 1) - (m + 1) = s + 1 by omega]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← ex_eq_ex_sitePhase]
      congr 4
      ring
    rw [hfree, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl (fun x hx => ?_)
    have hx' := mem_range.mp hx
    simp only [hTdef]
    rw [show x + (s - x) + 2 = s + 2 by omega]
    rw [show (1 / 2 : ℂ) ^ (s + 2) = (1 / 2 : ℂ) ^ (x + 1) * (1 / 2 : ℂ) ^ (s - x + 1) by
      rw [← pow_add]; congr 1; omega]
    ring
  have hz : ∑ i ∈ range 2, (1 / 2 : ℂ) ^ i * freeSum c L m (m + i) * g i = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, freeSum]
    have e0 : Ioo m (m + 0) = ∅ := by ext x; simp
    have e1 : Ioo m (m + 1) = ∅ := by
      ext x
      simp only [mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt]
      omega
    rw [e0, e1]
    simp
  have hR : HasSum (fun b : ℕ => (1 / 2 : ℂ) ^ b * freeSum c L m (m + b) * g b)
      (∑' p, T p) := by
    refine (hasSum_nat_add_iff' 2).mp ?_
    rw [hz, sub_zero]
    exact h3
  exact hR.tsum_eq.symm

theorem summable_pair_norm (L c m : ℕ) {g : ℕ → ℂ} (hg : ∀ b, ‖g b‖ ≤ 1) :
    Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * ‖freeSum c L m (m + b)‖ * ‖g b‖) := by
  have hgeo : Summable (fun b : ℕ => (b : ℝ) * (1 / 2 : ℝ) ^ b) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  refine Summable.of_nonneg_of_le (fun b => by positivity) (fun b => ?_) hgeo
  have h1 := norm_freeSum_le c L m b
  have h3 := hg b
  calc (1 / 2 : ℝ) ^ b * ‖freeSum c L m (m + b)‖ * ‖g b‖
      ≤ (1 / 2 : ℝ) ^ b * b * 1 := by gcongr
    _ = (b : ℝ) * (1 / 2 : ℝ) ^ b := by ring

theorem norm_tsum_pair_le (L c m : ℕ) {g : ℕ → ℂ} (hg : ∀ b, ‖g b‖ ≤ 1) :
    ‖∑' b : ℕ, (1 / 2 : ℂ) ^ b * freeSum c L m (m + b) * g b‖ ≤
      ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ‖freeSum c L m (m + b)‖ * ‖g b‖ := by
  refine tsum_of_norm_bounded (summable_pair_norm L c m hg).hasSum (fun b => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_half_complex]

/-- One cosine-walk step dominates the paired sum. -/
theorem pair_le_cosW_step (c m t : ℕ) {g : ℕ → ℂ} (hg : ∀ b, ‖g b‖ ≤ 1)
    (hgW : ∀ b, ‖g b‖ ≤ cosW c t (m + b)) :
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * ‖g b‖ ≤
      cosW c (t + 1) m := by
  rw [cosW_succ]
  refine (summable_pair_norm _ c m hg).tsum_le_tsum (fun b => ?_) (cosW_bounds c t m).2.2
  have h1 := norm_freeSum_le_cosWgt c (2 * t + 1) m b
  have h0 := cosWgt_nonneg c (2 * t + 1) m b
  have h2 := hgW b
  have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
  calc (1 / 2 : ℝ) ^ b * ‖freeSum c (2 * t + 1) m (m + b)‖ * ‖g b‖
      ≤ (1 / 2 : ℝ) ^ b * cosWgt c (2 * t + 1) m b * cosW c t (m + b) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (norm_nonneg _)
        exact mul_nonneg h3 h0

/-- **The two-step pairing identity** for the dual characteristic function. -/
theorem dualChar_two_step (n c m : ℕ) :
    dualChar (n + 2) (c * 2 ^ m) = ex (((c * 2 ^ m : ℕ) : ℝ) / 3 ^ (n + 3)) *
      ∑' b : ℕ, (1 / 2 : ℂ) ^ b * freeSum c (n + 2) m (m + b) * dualChar n (c * 2 ^ (m + b)) := by
  -- v4.36 port: `congr` unfolds the complex arithmetic; the congruences are named instead
  rw [dualChar_succ]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← pair_tsum_eq (n + 2) c m (g := fun b => dualChar n (c * 2 ^ (m + b)))
    (fun b => norm_dualChar_le_one _ _)]
  refine tsum_congr fun x => ?_
  rw [dualChar_succ]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · refine congrArg ex ?_
    push_cast
    ring
  · refine tsum_congr fun y => ?_
    refine congrArg (_ * ·) (congrArg (dualChar n) ?_)
    ring

/-- The first level, with the virtual `φ_{-1} ≡ 1`. -/
theorem dualChar_one_pair (c m : ℕ) :
    dualChar 1 (c * 2 ^ m) = ex (((c * 2 ^ m : ℕ) : ℝ) / 3 ^ 2) *
      ∑' b : ℕ, (1 / 2 : ℂ) ^ b * freeSum c 1 m (m + b) * (fun _ : ℕ => (1 : ℂ)) b := by
  rw [dualChar_succ]
  congr 1
  rw [← pair_tsum_eq 1 c m (g := fun _ : ℕ => (1 : ℂ)) (fun _ => by simp)]
  congr 1
  funext x
  rw [dualChar_zero]
  have hsum : ∑' y : ℕ, (1 / 2 : ℂ) ^ (y + 1) * (fun _ : ℕ => (1 : ℂ)) (x + y + 2) = 1 := by
    simp only [mul_one]
    exact tsum_half_pow_succ_complex
  rw [hsum, mul_one]
  congr 2
  push_cast
  ring

/-- The pinned walk is below the cosine walk: `‖φ_{2t+1}(c 2^m)‖ ≤ cosW c (t+1) m`. -/
theorem norm_dualChar_odd_le_cosW (c : ℕ) : ∀ t m : ℕ,
    ‖dualChar (2 * t + 1) (c * 2 ^ m)‖ ≤ cosW c (t + 1) m := by
  intro t
  induction t with
  | zero =>
    intro m
    rw [show 2 * 0 + 1 = 1 by rfl, dualChar_one_pair, norm_mul, norm_ex, one_mul]
    refine (norm_tsum_pair_le 1 c m (fun _ => by simp)).trans ?_
    exact pair_le_cosW_step c m 0 (fun _ => by simp) (fun b => by rw [cosW_zero]; simp)
  | succ t ih =>
    intro m
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, dualChar_two_step, norm_mul, norm_ex,
      one_mul]
    refine (norm_tsum_pair_le _ c m (g := fun b => dualChar (2 * t + 1) (c * 2 ^ (m + b)))
      (fun b => norm_dualChar_le_one _ _)).trans ?_
    rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring]
    exact pair_le_cosW_step c m (t + 1) (fun b => norm_dualChar_le_one _ _) (fun b => ih (m + b))

/-! ### Faithfulness: the word expansion -/

theorem ex_add' (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem dualOrbit_congr {a b : ℕ → ℕ} : ∀ n, (∀ i < n, a i = b i) → dualOrbit a n = dualOrbit b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [dualOrbit]
    rw [h n (by omega), dualOrbit_congr n (fun i hi => h i (by omega))]

theorem wordSeq_snoc_lt {n : ℕ} (w : Fin n → ℕ) (a i : ℕ) (hi : i < n) :
    wordSeq (Fin.snoc w a : Fin (n + 1) → ℕ) i = wordSeq w i := by
  unfold wordSeq
  rw [dif_pos (by omega), dif_pos hi]
  have : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
  rw [this, Fin.snoc_castSucc]

theorem wordSeq_snoc_last {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    wordSeq (Fin.snoc w a : Fin (n + 1) → ℕ) n = a + 1 := by
  unfold wordSeq
  rw [dif_pos (by omega)]
  have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [this, Fin.snoc_last]

theorem sum_snoc_succ {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    ∑ i, ((Fin.snoc w a : Fin (n + 1) → ℕ) i + 1) = (a + 1) + ∑ i, (w i + 1) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem hasSum_wordWeight (n : ℕ) :
    HasSum (fun w : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) 1 := by
  induction n with
  | zero =>
    have := hasSum_fintype (fun w : Fin 0 → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1)))
    simpa using this
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    have hf : (fun w : Fin (n + 1) → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) ∘
        (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)) =
        fun p : ℕ × (Fin n → ℕ) => (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (∑ i, (p.2 i + 1)) := by
      funext p
      simp only [Function.comp_apply, Fin.snocEquiv_apply]
      rw [sum_snoc_succ, pow_add]
    rw [hf]
    have h1' : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) 1 := by
      have := summable_half_pow_succ.hasSum
      rwa [tsum_half_pow_succ] at this
    have := h1'.mul ih (Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun w : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) summable_half_pow_succ ih.summable
      (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
      (fun w => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (∑ i, (w i + 1)); positivity))
    simpa using this

/-- The word term of the dual characteristic function. -/
noncomputable def dualTerm (n c : ℕ) (w : Fin n → ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ (∑ i, (w i + 1)) * ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1))

theorem norm_dualTerm (n c : ℕ) (w : Fin n → ℕ) :
    ‖dualTerm n c w‖ = (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) := by
  rw [dualTerm, norm_mul, norm_pow, norm_half_complex, norm_ex, mul_one]

theorem dualTerm_snoc (n c a : ℕ) (w : Fin n → ℕ) :
    dualTerm (n + 1) c (Fin.snoc w a) = ex ((c : ℝ) / 3 ^ (n + 2)) *
      ((1 / 2 : ℂ) ^ (a + 1) * dualTerm n (c * 2 ^ (a + 1)) w) := by
  unfold dualTerm
  rw [sum_snoc_succ, pow_add]
  have hK : dualOrbit (wordSeq (Fin.snoc w a : Fin (n + 1) → ℕ)) (n + 1) =
      3 * 2 ^ (a + 1) * dualOrbit (wordSeq w) n + 1 := by
    rw [dualOrbit, wordSeq_snoc_last]
    congr 2
    exact dualOrbit_congr n (fun i hi => wordSeq_snoc_lt w a i hi)
  rw [hK]
  have : (c : ℝ) * ((3 * 2 ^ (a + 1) * dualOrbit (wordSeq w) n + 1 : ℕ) : ℝ) / 3 ^ (n + 1 + 1) =
      (c : ℝ) / 3 ^ (n + 2) + ((c * 2 ^ (a + 1) : ℕ) : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1) := by
    push_cast
    field_simp
    ring
  rw [this, ex_add']
  ring

theorem hasSum_dualTerm (n : ℕ) : ∀ c : ℕ, HasSum (dualTerm n c) (dualChar n c) := by
  induction n with
  | zero =>
    intro c
    have := hasSum_fintype (dualTerm 0 c)
    convert this using 1
    simp [dualTerm, dualChar_zero, dualOrbit]
  | succ n ih =>
    intro c
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    set F : ℕ × (Fin n → ℕ) → ℂ := fun p => ex ((c : ℝ) / 3 ^ (n + 2)) *
      ((1 / 2 : ℂ) ^ (p.1 + 1) * dualTerm n (c * 2 ^ (p.1 + 1)) p.2) with hF
    have hcomp : dualTerm (n + 1) c ∘ (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)) = F := by
      funext p
      simp only [Function.comp_apply, hF]
      exact dualTerm_snoc n c p.1 p.2
    rw [hcomp]
    have hW := hasSum_wordWeight n
    have hnorm : Summable (fun p : ℕ × (Fin n → ℕ) =>
        (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (∑ i, (p.2 i + 1))) :=
      Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
        (g := fun w : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) summable_half_pow_succ
        hW.summable
        (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
        (fun w => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (∑ i, (w i + 1)); positivity)
    have hFs : Summable F := by
      refine Summable.of_norm_bounded hnorm (fun p => ?_)
      simp only [hF, norm_mul, norm_ex, one_mul, norm_pow, norm_half_complex, norm_dualTerm]
      exact le_refl _
    convert hFs.hasSum using 1
    rw [hFs.tsum_prod' (fun a => hFs.prod_factor a)]
    rw [dualChar_succ, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF]
    rw [tsum_mul_left, tsum_mul_left, (ih _).tsum_eq]

/-! ### The integer meaning: Terras counting -/

/-- The length-`n` valuation word of `N`, letters shifted down by one. -/
def valWordN (n N : ℕ) : Fin n → ℕ := fun i => vals N i - 1

/-- Words of total length `< K` (those whose integers below `2^K` are counted exactly). -/
def shortWords (n K : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range K).filter fun w => ∑ i, (w i + 1) + 1 ≤ K

theorem mem_shortWords {n K : ℕ} {w : Fin n → ℕ} :
    w ∈ shortWords n K ↔ ∑ i, (w i + 1) + 1 ≤ K := by
  unfold shortWords
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [mem_range]
    have : w i + 1 ≤ ∑ j, (w j + 1) :=
      Finset.single_le_sum (f := fun j => w j + 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

theorem shortWords_mono (n : ℕ) : Monotone (shortWords n) := by
  intro K K' hK w hw
  rw [mem_shortWords] at *
  omega

theorem shortWords_cover (n : ℕ) (w : Fin n → ℕ) : ∃ K, w ∈ shortWords n K :=
  ⟨∑ i, (w i + 1) + 1, mem_shortWords.mpr le_rfl⟩

theorem dualOrbit_vals_eq (n N : ℕ) (hN : Odd N) :
    dualOrbit (vals N) n = dualOrbit (wordSeq (valWordN n N)) n := by
  refine dualOrbit_congr n (fun i hi => ?_)
  unfold wordSeq valWordN
  rw [dif_pos hi]
  have := vals_pos N hN i
  simp only
  omega

theorem card_fiber (n K : ℕ) (w : Fin n → ℕ) (hw : ∑ i, (w i + 1) + 1 ≤ K) :
    ((Finset.range (2 ^ K)).filter (fun N => Odd N ∧ valWordN n N = w)).card =
      2 ^ (K - 1 - ∑ i, (w i + 1)) := by
  set L : List ℕ := List.ofFn (fun i => w i + 1) with hL
  have hLsum : L.sum = ∑ i, (w i + 1) := by rw [hL, List.sum_ofFn]
  have hLpos : ∀ a ∈ L, 1 ≤ a := by
    intro a ha
    rw [hL, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    omega
  have h := card_odd_vals_prefix L hLpos K (by rw [hLsum]; exact hw)
  rw [hLsum] at h
  rw [← h]
  congr 1
  apply Finset.filter_congr
  intro N _
  constructor
  · rintro ⟨hN, hw'⟩
    refine ⟨hN, fun i hi => ?_⟩
    have hi' : i < n := by simpa [hL] using hi
    simp only [hL, List.getElem_ofFn]
    subst hw'
    unfold valWordN
    have := vals_pos N hN i
    simp only
    omega
  · rintro ⟨hN, hv⟩
    refine ⟨hN, funext fun i => ?_⟩
    have := hv i.1 (by simp [hL])
    simp only [hL, List.getElem_ofFn] at this
    unfold valWordN
    rw [this]
    simp

theorem card_odd_range (K : ℕ) (hK : 1 ≤ K) :
    ((Finset.range (2 ^ K)).filter Odd).card = 2 ^ (K - 1) := by
  have h := card_fiber 0 K (fun i => Fin.elim0 i) (by simp; omega)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero] at h
  rw [← h]
  congr 1
  apply Finset.filter_congr
  intro N _
  simp only [iff_self_and]
  intro _
  funext i
  exact Fin.elim0 i

theorem two_pow_sub_div (m s : ℕ) (hs : s ≤ m) :
    (2 : ℂ) ^ (m - s) / 2 ^ m = (1 / 2 : ℂ) ^ s := by
  rw [div_eq_iff (pow_ne_zero _ two_ne_zero), one_div_pow, div_mul_eq_mul_div, one_mul,
    eq_div_iff (pow_ne_zero _ two_ne_zero),
    ← pow_add, Nat.sub_add_cancel hs]

theorem two_pow_sub_div_real (m s : ℕ) (hs : s ≤ m) :
    (2 : ℝ) ^ (m - s) / 2 ^ m = (1 / 2 : ℝ) ^ s := by
  rw [div_eq_iff (by positivity), one_div_pow, div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity),
    ← pow_add, Nat.sub_add_cancel hs]

theorem avg_sub_short_le (n c K : ℕ) (hK : 1 ≤ K) :
    ‖(∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
        ex ((c : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1) -
      ∑ w ∈ shortWords n K, dualTerm n c w‖ ≤
      1 - ∑ w ∈ shortWords n K, (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) := by
  set O := (Finset.range (2 ^ K)).filter Odd with hO
  set S := shortWords n K with hS
  set f : ℕ → ℂ := fun N => ex ((c : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1)) with hf
  have hmaps : ∀ N ∈ O.filter (fun N => valWordN n N ∈ S), valWordN n N ∈ S :=
    fun N hN => (mem_filter.mp hN).2
  have hfib : ∀ w ∈ S, (O.filter (fun N => valWordN n N ∈ S)).filter (fun N => valWordN n N = w) =
      (Finset.range (2 ^ K)).filter (fun N => Odd N ∧ valWordN n N = w) := by
    intro w hw
    ext N
    simp only [hO, mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4⟩
      exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h4 ▸ hw⟩, h4⟩
  have hgood : ∑ N ∈ O.filter (fun N => valWordN n N ∈ S), f N =
      ∑ w ∈ S, (2 : ℂ) ^ (K - 1 - ∑ i, (w i + 1)) *
        ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl (fun w hw => ?_)
    rw [hfib w hw]
    rw [sum_congr rfl (g := fun _ => ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1)))
      (fun N hN => by
        obtain ⟨_, hN1, hN2⟩ := mem_filter.mp hN
        simp only [hf]
        rw [dualOrbit_vals_eq n N hN1, hN2])]
    rw [sum_const, card_fiber n K w (mem_shortWords.mp hw), nsmul_eq_mul]
    push_cast
    ring
  have hcardgood : ((O.filter (fun N => valWordN n N ∈ S)).card : ℝ) =
      ∑ w ∈ S, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1)) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine sum_congr rfl (fun w hw => ?_)
    rw [hfib w hw, card_fiber n K w (mem_shortWords.mp hw)]
    push_cast
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not O (fun N => valWordN n N ∈ S) f
  have hcard := Finset.card_filter_add_card_filter_not (s := O)
    (fun N => valWordN n N ∈ S)
  have hOc : (O.card : ℝ) = 2 ^ (K - 1) := by rw [hO, card_odd_range K hK]; push_cast; ring
  have hshort : ∑ w ∈ S, dualTerm n c w =
      (∑ w ∈ S, (2 : ℂ) ^ (K - 1 - ∑ i, (w i + 1)) *
        ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1) := by
    rw [Finset.sum_div]
    refine sum_congr rfl (fun w hw => ?_)
    have hs := mem_shortWords.mp hw
    rw [dualTerm, ← two_pow_sub_div (K - 1) _ (by omega), div_mul_eq_mul_div]
  have hweight : ∑ w ∈ S, (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) =
      (∑ w ∈ S, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1))) / (2 : ℝ) ^ (K - 1) := by
    rw [Finset.sum_div]
    refine sum_congr rfl (fun w hw => ?_)
    have hs := mem_shortWords.mp hw
    rw [two_pow_sub_div_real _ _ (by omega)]
  rw [hshort, ← hgood, ← hsplit, add_div, add_sub_cancel_left, norm_div, norm_pow,
    Complex.norm_two]
  have hbad : ‖∑ N ∈ O.filter (fun N => ¬ valWordN n N ∈ S), f N‖ ≤
      ((O.filter (fun N => ¬ valWordN n N ∈ S)).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hf, norm_ex, sum_const, nsmul_eq_mul, mul_one]
    exact le_rfl
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  rw [div_le_iff₀ hpos, hweight, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul, ← hcardgood, ← hOc]
  have : ((O.filter (fun N => ¬ valWordN n N ∈ S)).card : ℝ) =
      (O.card : ℝ) - (O.filter (fun N => valWordN n N ∈ S)).card := by
    rw [← hcard]; push_cast; ring
  linarith

/-- **FROZEN (lap 15).  Faithfulness of `dualChar`:** it is the expectation of
`e(c·dualOrbit a n/3^{n+1})` over valuation words, each word `w` weighted `2^{-Σ(w i + 1)}`.
PROVED lap 16 (`hasSum_dualTerm`: snoc induction, `Fin.snocEquiv`, product of geometric sums). -/
theorem dualChar_eq_tsum (n c : ℕ) :
    dualChar n c = ∑' w : Fin n → ℕ, (1 / 2 : ℂ) ^ (∑ i, (w i + 1)) *
      ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1)) :=
  (hasSum_dualTerm n c).tsum_eq.symm

/-- **FROZEN (lap 15).  Tao's Proposition 1.17 for the dual Syracuse variable.**  One constant
`C` serves every unit twist `c` and every depth `n`.  Route: the two-step pairing identity puts the
free sum at level `2t+1`, the recursion of `cosW c t m`; then `exists_uniform_cosW`.
PROVED lap 15 (`norm_dualChar_odd_le_cosW`, `pair_tsum_eq`, `dualChar_two_step`). -/
@[blueprint (title := "Dual Syracuse residue: its characteristic function at unit frequencies decays like n^-2, uniformly")]
theorem exists_norm_dualChar_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ n : ℕ,
    ‖dualChar n c‖ ≤ C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, hW⟩ := exists_uniform_cosW
  refine ⟨max (9 * C) 1, le_trans zero_le_one (le_max_right _ _), fun c hc n => ?_⟩
  have hodd : ∀ t m, ‖dualChar (2 * t + 1) (c * 2 ^ m)‖ ≤ C / ((t : ℝ) + 1) ^ 2 := by
    intro t m
    refine (norm_dualChar_odd_le_cosW c t m).trans ?_
    have h := hW c hc (t + 1) m
    rw [show max (t + 1) 1 = t + 1 from max_eq_left (by omega)] at h
    simpa using h
  have hmax : 9 * C ≤ max (9 * C) 1 := le_max_left _ _
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases t with _ | t
    · simp only [mul_zero, Nat.cast_zero, zero_add, one_pow, div_one]
      exact (norm_dualChar_le_one 0 c).trans (le_max_right _ _)
    · rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, dualChar_succ, norm_mul, norm_ex, one_mul]
      refine (norm_tsum_half_pow_mul_le (fun a => hodd t (a + 1))).trans ?_
      have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have h1 : C * ((2 * (t : ℝ) + 1 + 1) + 1) ^ 2 ≤ 9 * C * ((t : ℝ) + 1) ^ 2 := by
        nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ (t : ℝ) * (5 * t + 6) by positivity)]
      have h2 : 9 * C * ((t : ℝ) + 1) ^ 2 ≤ max (9 * C) 1 * ((t : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hmax (by positivity)
      linarith
  · have h := hodd t 0
    simp only [pow_zero, mul_one] at h
    refine h.trans ?_
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h1 : C * ((2 * (t : ℝ) + 1) + 1) ^ 2 ≤ 9 * C * ((t : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ (5 * (t : ℝ) + 5) * ((t : ℝ) + 1) by positivity)]
    have h2 : 9 * C * ((t : ℝ) + 1) ^ 2 ≤ max (9 * C) 1 * ((t : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    linarith

/-- **FROZEN (lap 15).  The integer meaning of `dualChar`:** over odd `N < 2^K`, the empirical
characteristic function of the dual orbit residue of `N`'s valuations tends to `φ_n(c)`.
Route: partition by the first `n` valuations, `card_odd_vals_prefix`, mass of long words `→ 0`.
PROVED lap 16 (`avg_sub_short_le`: the error is at most the geometric mass of the words of total
length `≥ K`). -/
theorem tendsto_avg_dualOrbit (n c : ℕ) :
    Tendsto (fun K : ℕ =>
        (∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
            ex ((c : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1))
      atTop (𝓝 (dualChar n c)) := by
  have hfin := tendsto_atTop_finset_of_monotone (shortWords_mono n) (shortWords_cover n)
  have hT : Tendsto (fun K => ∑ w ∈ shortWords n K, dualTerm n c w) atTop (𝓝 (dualChar n c)) :=
    (hasSum_dualTerm n c).comp hfin
  have hW : Tendsto (fun K => ∑ w ∈ shortWords n K, (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) atTop (𝓝 1) :=
    (hasSum_wordWeight n).comp hfin
  have hE : Tendsto (fun K => 1 - ∑ w ∈ shortWords n K, (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hW
  have hD : Tendsto (fun K : ℕ =>
        (∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
            ex ((c : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1) -
          ∑ w ∈ shortWords n K, dualTerm n c w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun K => norm_nonneg _)) ?_ hE
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact avg_sub_short_le n c K hK
  simpa using hD.add hT


/-! ### Renewal-time equidistribution: frequency reduction and the tail error -/

theorem ex_zero' : ex 0 = 1 := by unfold ex; simp

theorem ex_natCast (q : ℕ) : ex (q : ℝ) = 1 := by
  have := ex_nat_add q 0
  rw [add_zero] at this
  rw [this, ex_zero']

theorem dualChar_three_mul (n : ℕ) : ∀ c : ℕ, dualChar (n + 1) (3 * c) = dualChar n c := by
  induction n with
  | zero =>
    intro c
    rw [dualChar_succ, dualChar_zero]
    have h1 : ∀ a : ℕ, dualChar 0 (3 * c * 2 ^ (a + 1)) = 1 := by
      intro a
      rw [dualChar_zero]
      have : (((3 * c * 2 ^ (a + 1) : ℕ) : ℝ) / 3) = ((c * 2 ^ (a + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, ex_natCast]
    simp only [h1, mul_one, tsum_half_pow_succ_complex]
    congr 1
    push_cast
    ring
  | succ n ih =>
    intro c
    rw [dualChar_succ, dualChar_succ n c]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      funext a
      rw [show 3 * c * 2 ^ (a + 1) = 3 * (c * 2 ^ (a + 1)) by ring, ih]

theorem dualChar_pow_three_mul (s : ℕ) : ∀ n c : ℕ, dualChar (n + s) (3 ^ s * c) = dualChar n c := by
  induction s with
  | zero => intro n c; simp
  | succ s ih =>
    intro n c
    rw [show n + (s + 1) = (n + s) + 1 by ring, pow_succ, mul_comm (3 ^ s) 3, mul_assoc,
      dualChar_three_mul, ih]

/-- Every nonzero frequency: the dual characteristic function tends to zero in depth. -/
theorem tendsto_norm_dualChar (c : ℕ) (hc : c ≠ 0) :
    Tendsto (fun n => ‖dualChar n c‖) atTop (𝓝 0) := by
  obtain ⟨s, c', hc', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc 3 (by norm_num)
  obtain ⟨C, hC, hdec⟩ := exists_norm_dualChar_le
  have h1 : Tendsto (fun m : ℕ => C / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 := h1.comp (tendsto_sub_atTop_nat s)
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h2
  filter_upwards [eventually_ge_atTop s] with n hn
  have := dualChar_pow_three_mul s (n - s) c'
  rw [Nat.sub_add_cancel hn] at this
  rw [this]
  exact hdec c' hc' (n - s)

theorem fourier_eq_ex (h : ℤ) (x : ℝ) :
    fourier h ((x : ℝ) : AddCircle (1 : ℝ)) = ex ((h : ℝ) * x) := by
  rw [fourier_coe_apply]
  unfold ex
  congr 1
  push_cast
  ring

theorem norm_ex_sub_one_le (t : ℝ) : ‖ex t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  unfold ex
  have he : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [he]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

theorem ex_neg' (t : ℝ) : ex (-t) = (starRingEnd ℂ) (ex t) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The integer average of the dual phase at an integer frequency. -/
noncomputable def dualAvg (n K : ℕ) (h : ℤ) : ℂ :=
  (∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
    ex ((h : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1)

theorem tendsto_norm_dualAvg (n : ℕ) (h : ℤ) :
    Tendsto (fun K => ‖dualAvg n K h‖) atTop (𝓝 ‖dualChar n h.natAbs‖) := by
  rcases Int.natAbs_eq h with hh | hh
  · have := tendsto_avg_dualOrbit n h.natAbs
    refine (this.norm).congr (fun K => ?_)
    unfold dualAvg
    rw [hh]
    simp only [Int.natAbs_natCast, Int.cast_natCast]
  · have heq : ∀ K, dualAvg n K h = (starRingEnd ℂ) ((∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
        ex ((h.natAbs : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))) / (2 : ℂ) ^ (K - 1)) := by
      intro K
      unfold dualAvg
      rw [map_div₀, map_sum]
      congr 1
      · refine sum_congr rfl (fun N _ => ?_)
        rw [← ex_neg']
        congr 1
        have hR : (h : ℝ) = -((h.natAbs : ℕ) : ℝ) := by
          have := congrArg (fun x : ℤ => (x : ℝ)) hh
          simpa only [Int.cast_neg, Int.cast_natCast] using this
        rw [hR]
        ring
      · rw [map_pow, map_ofNat]
    have := ((Complex.continuous_conj.tendsto _).comp (tendsto_avg_dualOrbit n h.natAbs)).norm
    rw [Complex.norm_conj] at this
    refine this.congr (fun K => ?_)
    simp only [Function.comp_apply]
    rw [heq K]

/-- The renewal-time base-2 shift is the dual phase up to `2π|h|/3^{n+1}`. -/
theorem norm_ex_shift_sub_le (n N : ℕ) (hN : Odd N) (h : ℤ) :
    ‖ex ((h : ℝ) * (2 ^ psum (vals N) n * mirrorNat N)) -
      ex ((h : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))‖ ≤ 2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1) := by
  set a := vals N with ha_def
  have ha : ∀ i, 1 ≤ a i := vals_pos N hN
  set θ : ℝ := mirror (fun i => a (n + 1 + i)) / 2 ^ a n with hθ
  have hθ0 : 0 ≤ θ := by
    apply div_nonneg _ (by positivity)
    linarith [mirror_ge_one_third (fun i => a (n + 1 + i))]
  have hθ1 : θ < 1 := by
    have htail := mirror_le_two_fifths (fun i => a (n + 1 + i)) (fun i => ha (n + 1 + i))
    have hpow : (2 : ℝ) ≤ 2 ^ a n := by
      simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (ha n))
    rw [hθ, div_lt_iff₀ (by positivity)]
    nlinarith
  have hid := mirror_dual_identity a n
  have hM : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  have hz : (2 : ℝ) ^ psum a n * mirrorNat N = (dualOrbit a n + θ) / 3 ^ (n + 1) := by
    rw [eq_div_iff hM.ne', mirrorNat, ← ha_def, hθ, ← hid]
    ring
  rw [hz, show (h : ℝ) * ((dualOrbit a n + θ) / 3 ^ (n + 1)) =
      (h : ℝ) * dualOrbit a n / 3 ^ (n + 1) + (h : ℝ) * θ / 3 ^ (n + 1) by ring, ex_add',
    ← mul_sub_one, norm_mul, norm_ex, one_mul]
  refine (norm_ex_sub_one_le _).trans ?_
  rw [abs_div, abs_mul, abs_of_nonneg hθ0, abs_of_pos hM, mul_div_assoc']
  gcongr
  calc |(h : ℝ)| * θ ≤ |(h : ℝ)| * 1 := by gcongr
    _ = |(h : ℝ)| := mul_one _


/-- **FROZEN (lap 15).  Renewal-time equidistribution of Collatz mirrors on integers.**  For a
random odd `N < 2^K`, the base-2 shift of `mirrorNat N` at its `n`-th renewal time
`A_n(N) = psum (vals N) n` equidistributes as `n → ∞` (then `K → ∞`).  The renewal-time twin of
`collatz_ensemble_equidist_uncond` (fixed time `t`).  Route: `mirror_digits`, Weyl over the
filter `atTop.curry atTop`, `tendsto_avg_dualOrbit`, `exists_norm_dualChar_le` (frequencies
`h = 3^s h'` reduce to depth `n - s`).  PROVED lap 16 (`FiniteWeyl.tendsto_share_Ico` along
`atTop.curry atTop`; `dualChar_pow_three_mul`, `tendsto_norm_dualAvg`, `norm_ex_shift_sub_le`). -/
@[blueprint (title := "Collatz integers: base-2 shifts of the mirror at the renewal times equidistribute")]
theorem collatz_renewal_equidist
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (2 ^ psum (vals N) n * mirrorNat N) ∈ Set.Ico u v).card : ℝ) /
            2 ^ (K - 1) - (v - u)| < ε := by
  let s : ℕ × ℕ → Finset ℕ := fun p => (Finset.range (2 ^ p.2)).filter Odd
  let z : ℕ × ℕ → ℕ → ℝ := fun p N => 2 ^ psum (vals N) p.1 * mirrorNat N
  have hcardR : ∀ n K, 1 ≤ K → ((s (n, K)).card : ℝ) = 2 ^ (K - 1) := by
    intro n K hK
    show (((Finset.range (2 ^ K)).filter Odd).card : ℝ) = 2 ^ (K - 1)
    rw [card_odd_range K hK]
    push_cast
    ring
  have hs : ∀ᶠ p in (atTop : Filter ℕ).curry atTop, (s p).Nonempty := by
    rw [eventually_curry_iff]
    refine Eventually.of_forall (fun n => ?_)
    filter_upwards [eventually_ge_atTop 1] with K hK
    refine ⟨1, ?_⟩
    show 1 ∈ (Finset.range (2 ^ K)).filter Odd
    rw [mem_filter, mem_range]
    exact ⟨Nat.one_lt_two_pow (by omega), odd_one⟩
  have hW : ∀ h : ℤ, h ≠ 0 → Tendsto (FiniteWeyl.fMean s z (fourier (T := (1 : ℝ)) h))
      ((atTop : Filter ℕ).curry atTop) (𝓝 0) := by
    intro h hh
    rw [Metric.tendsto_nhds]
    intro δ hδ
    rw [eventually_curry_iff]
    have hA := (tendsto_norm_dualChar h.natAbs (Int.natAbs_ne_zero.mpr hh)).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / 3 by linarith))
    have hB : ∀ᶠ n : ℕ in atTop, 2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1) < δ / 3 := by
      have : Tendsto (fun n : ℕ => 2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 3)).comp (tendsto_add_atTop_nat 1))
      exact this.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hA, hB] with n hn1 hn2
    have hK := (tendsto_norm_dualAvg n h).eventually
      (Iio_mem_nhds (show ‖dualChar n h.natAbs‖ < 2 * δ / 3 by linarith))
    filter_upwards [hK, eventually_ge_atTop 1] with K hK1 hK2
    rw [dist_zero_right]
    have hdiff : ‖FiniteWeyl.fMean s z (fourier (T := (1 : ℝ)) h) (n, K) - dualAvg n K h‖ ≤
        2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1) := by
      have hcC : ((s (n, K)).card : ℂ) = (2 : ℂ) ^ (K - 1) := by
        have := hcardR n K hK2
        exact_mod_cast this
      unfold FiniteWeyl.fMean dualAvg
      rw [hcC, ← sub_div, ← sum_sub_distrib, norm_div, norm_pow, Complex.norm_two,
        div_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ N ∈ s (n, K), ‖fourier h ((z (n, K) N : ℝ) : AddCircle (1 : ℝ)) -
              ex ((h : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))‖
          ≤ ∑ _N ∈ s (n, K), 2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1) := by
            refine sum_le_sum (fun N hN => ?_)
            rw [fourier_eq_ex]
            exact norm_ex_shift_sub_le n N (mem_filter.mp hN).2 h
        _ = 2 * Real.pi * |(h : ℝ)| / 3 ^ (n + 1) * 2 ^ (K - 1) := by
            rw [sum_const, nsmul_eq_mul, hcardR n K hK2, mul_comm]
    have := norm_le_insert' (FiniteWeyl.fMean s z (fourier (T := (1 : ℝ)) h) (n, K))
      (dualAvg n K h)
    linarith
  have hT := FiniteWeyl.tendsto_share_Ico (s := s) (z := z) hs hW u v hu huv hv
  rw [Metric.tendsto_nhds] at hT
  have hev := hT ε hε
  rw [eventually_curry_iff, eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hn₀ n hn).and (eventually_ge_atTop 1))
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨h1, h2⟩ := hK₀ K hK
  rw [Real.dist_eq] at h1
  have e1 : ((s (n, K)).filter fun x => Int.fract (z (n, K) x) ∈ Set.Ico u v) =
      (Finset.range (2 ^ K)).filter fun N : ℕ =>
        Odd N ∧ Int.fract (2 ^ psum (vals N) n * mirrorNat N) ∈ Set.Ico u v := by
    show ((Finset.range (2 ^ K)).filter Odd).filter _ = _
    rw [Finset.filter_filter]
  rw [e1, hcardR n K h2] at h1
  exact h1


end NormalNumbers.CollatzMirror
