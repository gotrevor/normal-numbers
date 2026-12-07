/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Conjugate drift: mixed-slope number systems on `ℤ[√2]`

A full-branch piecewise-linear map of `[0, 1)` with slopes `γ j` and offsets `c j` in `ℤ[√2]`
preserves Lebesgue measure, and its digits are i.i.d. for almost every point: it is the closest
relative of an integer base.  For a point of the field, follow the *Galois conjugate* of the orbit.
It obeys `x' ↦ γ' x' - c'`, a multiplicative walk driven by the digits.

**Lemma (`conj_tendsto_atTop`, `drift_nonneg`).**  An orbit in `ℤ[√2]` that stays bounded in the
first embedding and never repeats has conjugates tending to infinity (only finitely many lattice
points have both embeddings bounded), so the running average of `log |γ'|` along the orbit has
`liminf ≥ 0`.

**Corollary (`not_injective_of_negative_drift`).**  If the digit frequencies converge to weights
`p` with `∑ p j * log |γ' j| < 0`, the orbit repeats.  When `p` is the Lebesgue weight vector this
says: no point of the field is normal for the system.

**Two regimes.**  With `λ' = ∑ |I_j| log |γ' j|` the Lebesgue average:
* `λ' < 0` ("Collatz regime"): provably nothing in the field is normal; conjecturally every field
  point is eventually periodic (`FiniteExpansionsA` for system A below);
* `λ' > 0` ("Borel regime"): conjecturally every non-periodic field point is generic.  Base 2 is
  here (`γ' = 2`, the lemma is vacuous), and that conjecture contains Borel's.
The lemma is the field analogue of the classical remark that a divergent `3x + 1` orbit needs
odd-step frequency at least `log 2 / log 3`; there the driving place is 2-adic and the size real,
here the driver is one real embedding and the size is the other.

Coordinates are scaled by 2 (points `(a + b √2) / 2` of `[0, 1)` become `a + b √2` in `[0, 2)`).

**Weight.**  Elementary.  Touches no number in base 2.  Non-normality of field elements in a Pisot
base is classical (Schmidt 1980); what is recorded here is the mixed-slope dichotomy and the
two-regime family.  As a compass for `11` in `√2` it only says a proof must use non-periodicity.

Numerics with controls: `experiments/conjugate_drift/gls.py`, `gls2.py` (exact arithmetic;
base 2 as the control system, where nothing is periodic).
-/

namespace NormalNumbers.ConjugateDrift

open Filter Topology Function

/-- The first real embedding of `ℤ[√2]`. -/
noncomputable def σ₁ (z : Zsqrtd 2) : ℝ := z.re + z.im * Real.sqrt 2

/-- The second real embedding (the Galois conjugate). -/
noncomputable def σ₂ (z : Zsqrtd 2) : ℝ := z.re - z.im * Real.sqrt 2

theorem σ₁_mul (a b : Zsqrtd 2) : σ₁ (a * b) = σ₁ a * σ₁ b := by
  simp only [σ₁, Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast
  have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (-((a.im : ℝ) * b.im)) * this

theorem σ₂_mul (a b : Zsqrtd 2) : σ₂ (a * b) = σ₂ a * σ₂ b := by
  simp only [σ₂, Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast
  have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (-((a.im : ℝ) * b.im)) * this

theorem σ₁_sub (a b : Zsqrtd 2) : σ₁ (a - b) = σ₁ a - σ₁ b := by
  simp only [σ₁, Zsqrtd.re_sub, Zsqrtd.im_sub]; push_cast; ring

theorem σ₂_sub (a b : Zsqrtd 2) : σ₂ (a - b) = σ₂ a - σ₂ b := by
  simp only [σ₂, Zsqrtd.re_sub, Zsqrtd.im_sub]; push_cast; ring

/-- **Lattice discreteness.**  A sequence in `ℤ[√2]` that never repeats and is bounded in the
first embedding has conjugates tending to infinity.

English proof: `z ↦ (σ₁ z, σ₂ z)` embeds `ℤ[√2]` as a lattice in `ℝ²`
(`re = (σ₁ + σ₂) / 2`, `im = (σ₁ - σ₂) / (2 √2)`), so a box `|σ₁| ≤ B`, `|σ₂| ≤ X` holds finitely
many points, and an injective sequence leaves every finite set. -/
theorem conj_tendsto_atTop (x : ℕ → Zsqrtd 2) (B : ℝ) (hinj : Injective x)
    (hbd : ∀ n, |σ₁ (x n)| ≤ B) :
    Tendsto (fun n => |σ₂ (x n)|) atTop atTop := by
  have hs1 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [Filter.tendsto_atTop]
  intro b
  let M : ℤ := ⌈|B| + |b|⌉
  let T : Set (Zsqrtd 2) := (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : Zsqrtd 2)) ''
    (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)
  have hT : T.Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  have hfin : (x ⁻¹' T).Finite := hT.preimage hinj.injOn
  rw [← Nat.cofinite_eq_atTop]
  refine Filter.eventually_cofinite.2 (hfin.subset ?_)
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  have h1 := abs_le.1 (hbd n)
  have h2 := abs_lt.1 hn
  have hM : |B| + |b| ≤ (M:ℝ) := Int.le_ceil _
  have hB := le_abs_self B
  have hb := le_abs_self b
  have hB0 := abs_nonneg B
  have hb0 := abs_nonneg b
  simp only [σ₁, σ₂] at h1 h2
  refine ⟨((x n).re, (x n).im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · have : (-(M:ℝ)) ≤ (x n).re := by linarith
    exact_mod_cast this
  · have : ((x n).re : ℝ) ≤ M := by linarith
    exact_mod_cast this
  · have : (-(M:ℝ)) ≤ (x n).im := by
      rcases le_total 0 ((x n).im : ℝ) with h | h
      · linarith
      · have := mul_le_mul_of_nonpos_left hs1 h; linarith
    exact_mod_cast this
  · have : ((x n).im : ℝ) ≤ M := by
      rcases le_total 0 ((x n).im : ℝ) with h | h
      · have := mul_le_mul_of_nonneg_left hs1 h; linarith
      · linarith
    exact_mod_cast this

/-- **Conjugate drift lemma.**  Along a non-repeating orbit of an affine digit system on
`ℤ[√2]`, bounded in the first embedding, the running sum of `log |γ'|` is eventually
`≥ -ε n` for every `ε > 0`.

English proof: by `conj_tendsto_atTop`, `|x'_n| ≥ X₀` from some `n₀` on.  Then
`|x'_(n+1)| ≤ |γ'| |x'_n| + C ≤ |γ'| |x'_n| (1 + C / (m X₀))` with `C = max |c'|`,
`m = min |γ'| > 0`.  Taking logs and summing, `log X₀ ≤ log |x'_n| ≤ log |x'_(n₀)| +
∑_{n₀ ≤ k < n} (log |γ'_(i k)| + η)` with `η → 0` as `X₀ → ∞`.
Evidence: on every escaping orbit of system B, `(1/n) log |x'_n|` and the running average agree
to `1e-4` at `n = 20000`; on base 2 (control) both equal `log 2`. -/
theorem drift_nonneg {k : ℕ} (γ c : Fin k → Zsqrtd 2) (i : ℕ → Fin k) (x : ℕ → Zsqrtd 2)
    (B : ℝ) (hγ : ∀ j, σ₂ (γ j) ≠ 0)
    (hstep : ∀ n, x (n + 1) = γ (i n) * x n - c (i n))
    (hbd : ∀ n, |σ₁ (x n)| ≤ B) (hinj : Injective x) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      -(ε * n) ≤ ∑ m ∈ Finset.range n, Real.log |σ₂ (γ (i m))| := by
  intro ε hε
  have hgpos : ∀ m, 0 < |σ₂ (γ (i m))| := fun m => abs_pos.2 (hγ _)
  have hC : ∀ j, |σ₂ (c j)| ≤ ∑ j, |σ₂ (c j)| := fun j =>
    Finset.single_le_sum (f := fun j => |σ₂ (c j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have he : 0 < Real.exp (ε / 2) - 1 := by
    have := Real.add_one_lt_exp (show ε / 2 ≠ 0 by positivity); linarith
  have hX : ∀ j, (∑ j, |σ₂ (c j)|) / (|σ₂ (γ j)| * (Real.exp (ε / 2) - 1)) ≤
      max 1 (∑ j, (∑ j, |σ₂ (c j)|) / (|σ₂ (γ j)| * (Real.exp (ε / 2) - 1))) := fun j =>
    le_trans (Finset.single_le_sum
      (f := fun j => (∑ j, |σ₂ (c j)|) / (|σ₂ (γ j)| * (Real.exp (ε / 2) - 1)))
      (fun j _ => by
        have := abs_pos.2 (hγ j)
        have : 0 ≤ ∑ j, |σ₂ (c j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
        positivity) (Finset.mem_univ j)) (le_max_right _ _)
  set X₀ := max 1 (∑ j, (∑ j, |σ₂ (c j)|) / (|σ₂ (γ j)| * (Real.exp (ε / 2) - 1))) with hX₀
  set C := ∑ j, |σ₂ (c j)| with hCdef
  have hX1 : 1 ≤ X₀ := le_max_left _ _
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    ((conj_tendsto_atTop x B hinj hbd).eventually_ge_atTop X₀)
  have hstep' : ∀ n ≥ n₀, Real.log |σ₂ (x (n + 1))| ≤
      Real.log |σ₂ (γ (i n))| + Real.log |σ₂ (x n)| + ε / 2 := by
    intro n hn
    have hyn : X₀ ≤ |σ₂ (x n)| := hn₀ n hn
    have hyn1 : X₀ ≤ |σ₂ (x (n + 1))| := hn₀ (n + 1) (by omega)
    have hgn := hgpos n
    have hy0 : 0 < |σ₂ (x n)| := by linarith
    have key : |σ₂ (x (n + 1))| ≤ |σ₂ (γ (i n))| * |σ₂ (x n)| * Real.exp (ε / 2) := by
      have h1 : |σ₂ (x (n + 1))| ≤ |σ₂ (γ (i n))| * |σ₂ (x n)| + C := by
        rw [hstep, σ₂_sub, σ₂_mul, ← abs_mul]
        have := hC (i n)
        refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
          linarith [le_abs_self (σ₂ (γ (i n)) * σ₂ (x n)), neg_abs_le (σ₂ (γ (i n)) * σ₂ (x n)),
            le_abs_self (σ₂ (c (i n))), neg_abs_le (σ₂ (c (i n)))]
      have h2 : C ≤ |σ₂ (x n)| * (|σ₂ (γ (i n))| * (Real.exp (ε / 2) - 1)) :=
        (div_le_iff₀ (by positivity)).1 ((hX (i n)).trans hyn)
      nlinarith
    calc Real.log |σ₂ (x (n + 1))|
        ≤ Real.log (|σ₂ (γ (i n))| * |σ₂ (x n)| * Real.exp (ε / 2)) :=
          Real.log_le_log (by linarith) key
      _ = _ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hgn.ne' hy0.ne',
            Real.log_exp]
  have hind : ∀ d : ℕ, Real.log |σ₂ (x (n₀ + d))| ≤ Real.log |σ₂ (x n₀)| +
      ∑ m ∈ Finset.range d, Real.log |σ₂ (γ (i (n₀ + m)))| + d * (ε / 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← add_assoc n₀ d 1]
      have := hstep' (n₀ + d) (by omega)
      push_cast; linarith
  refine ⟨max n₀ ⌈2 * abs (∑ m ∈ Finset.range n₀, Real.log |σ₂ (γ (i m))| -
    Real.log |σ₂ (x n₀)|) / ε⌉₊, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = n₀ + d := ⟨n - n₀, by have := le_of_max_le_left hn; omega⟩
  have h1 := hind d
  have h0 : 0 ≤ Real.log |σ₂ (x (n₀ + d))| := Real.log_nonneg (le_trans hX1 (hn₀ _ (by omega)))
  rw [Finset.sum_range_add]
  have hN := le_trans (Nat.le_ceil _) (show (⌈2 * abs (∑ m ∈ Finset.range n₀,
    Real.log |σ₂ (γ (i m))| - Real.log |σ₂ (x n₀)|) / ε⌉₊ : ℝ) ≤ ((n₀ + d : ℕ) : ℝ) by
      exact_mod_cast le_of_max_le_right hn)
  rw [div_le_iff₀ hε] at hN
  have := neg_abs_le (∑ m ∈ Finset.range n₀, Real.log |σ₂ (γ (i m))| - Real.log |σ₂ (x n₀)|)
  have hn0 : 0 ≤ (n₀ : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
  push_cast at hN ⊢
  nlinarith

/-- **Negative drift forces a repeat.**  If the digit frequencies converge to `p` and the
`p`-average of `log |γ'|` is negative, the orbit is not injective (so it is eventually periodic).

English proof: the running average of `log |γ'_(i m)|` is
`∑ j, freq_n j * log |γ' j|`, which converges to the negative number `∑ j, p j * log |γ' j|`,
contradicting `drift_nonneg`. -/
theorem not_injective_of_negative_drift {k : ℕ} (γ c : Fin k → Zsqrtd 2) (i : ℕ → Fin k)
    (x : ℕ → Zsqrtd 2) (B : ℝ) (hγ : ∀ j, σ₂ (γ j) ≠ 0)
    (hstep : ∀ n, x (n + 1) = γ (i n) * x n - c (i n))
    (hbd : ∀ n, |σ₁ (x n)| ≤ B)
    (p : Fin k → ℝ)
    (hfreq : ∀ j, Tendsto
      (fun n : ℕ => (((Finset.range n).filter (fun m => i m = j)).card : ℝ) / n) atTop (𝓝 (p j)))
    (hneg : ∑ j, p j * Real.log |σ₂ (γ j)| < 0) :
    ¬ Injective x := by
  intro hinj
  have hreg : ∀ n, ∑ m ∈ Finset.range n, Real.log |σ₂ (γ (i m))| =
      ∑ j, (((Finset.range n).filter (fun m => i m = j)).card : ℝ) * Real.log |σ₂ (γ j)| := by
    intro n
    rw [← Finset.sum_fiberwise (Finset.range n) i (fun m => Real.log |σ₂ (γ (i m))|)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.1 hm).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hlim : Tendsto (fun n : ℕ => ∑ j, ((((Finset.range n).filter (fun m => i m = j)).card : ℝ)
      / n) * Real.log |σ₂ (γ j)|) atTop (𝓝 (∑ j, p j * Real.log |σ₂ (γ j)|)) :=
    tendsto_finsetSum _ fun j _ => (hfreq j).mul_const _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show ∑ j, p j * Real.log |σ₂ (γ j)| < (∑ j, p j * Real.log |σ₂ (γ j)|) / 2 by linarith)))
  obtain ⟨N₂, hN₂⟩ := drift_nonneg γ c i x B hγ hstep hbd hinj
    (-(∑ j, p j * Real.log |σ₂ (γ j)|) / 2) (by linarith)
  have h1 := hN₁ (N₁ + N₂ + 1) (by omega)
  have h2 := hN₂ (N₁ + N₂ + 1) (by omega)
  rw [hreg] at h2
  have hpos : (0:ℝ) < ((N₁ + N₂ + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ∀ n : ℕ, ∑ j, ((((Finset.range n).filter (fun m => i m = j)).card : ℝ) / n) *
      Real.log |σ₂ (γ j)| = (∑ j, (((Finset.range n).filter (fun m => i m = j)).card : ℝ) *
      Real.log |σ₂ (γ j)|) / n := by
    intro n; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hdiv, div_lt_iff₀ hpos] at h1
  linarith

/-! ## System A: slopes `2`, `1 + √2`, `6 + 4 √2` (the "Collatz regime") -/

/-- Slopes of system A.  Conjugates: `2`, `1 - √2 ≈ -0.414`, `6 - 4 √2 ≈ 0.343`. -/
def γA : Fin 3 → Zsqrtd 2 := ![2, ⟨1, 1⟩, ⟨6, 4⟩]

/-- Offsets of system A in the scaled coordinate. -/
def cA : Fin 3 → Zsqrtd 2 := ![0, ⟨1, 1⟩, ⟨10, 8⟩]

/-- The digit of a scaled point: branch cuts at `1` and `2 √2 - 1` (i.e. `1/2` and `√2 - 1/2`). -/
noncomputable def digitA (z : Zsqrtd 2) : Fin 3 :=
  if σ₁ z < 1 then 0 else if σ₁ z < 2 * Real.sqrt 2 - 1 then 1 else 2

/-- One step of system A. -/
noncomputable def stepA (z : Zsqrtd 2) : Zsqrtd 2 := γA (digitA z) * z - cA (digitA z)

/-- Lebesgue weights of the three branches: `1/2`, `√2 - 1`, `(3 - 2 √2) / 2`. -/
noncomputable def pA : Fin 3 → ℝ := ![1 / 2, Real.sqrt 2 - 1, (3 - 2 * Real.sqrt 2) / 2]

/-- System A maps `[0, 2)` to itself.

Hand-checked at the three branch endpoints; each branch is onto `[0, 2)`. -/
theorem stepA_mem (z : Zsqrtd 2) (h0 : 0 ≤ σ₁ z) (h2 : σ₁ z < 2) :
    0 ≤ σ₁ (stepA z) ∧ σ₁ (stepA z) < 2 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr0 := Real.sqrt_nonneg 2
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have hhi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt'] <;> norm_num
  unfold stepA digitA
  split_ifs with ha hb <;> simp only [σ₁_mul, σ₁_sub, γA, cA] <;> simp [σ₁] at * <;>
    (have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
     have hr0 := Real.sqrt_nonneg 2
     constructor <;> nlinarith)

/-- The Lebesgue-average conjugate exponent of system A is negative (numerically `-0.110`).

`0.5 log 2 + 0.4142 log 0.4142 + 0.0858 log 0.3431
= 0.3466 - 0.3651 - 0.0918`. -/
theorem driftA_neg : ∑ j, pA j * Real.log |σ₂ (γA j)| < 0 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have hhi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt'] <;> norm_num
  have e1 : |σ₂ (γA 0)| = 2 := by simp [γA, σ₂]
  have e2 : |σ₂ (γA 1)| = Real.sqrt 2 - 1 := by
    simp [γA, σ₂]; rw [abs_of_neg (by linarith)]; ring
  have e3 : |σ₂ (γA 2)| = 2 * (Real.sqrt 2 - 1) ^ 2 := by
    simp [γA, σ₂]; rw [abs_of_pos (by linarith)]; nlinarith
  have hs : 0 < Real.sqrt 2 - 1 := by linarith
  rw [Fin.sum_univ_three, e1, e2, e3, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hneg : Real.log (2 * (Real.sqrt 2 - 1)) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) hs.ne'] at hneg
  simp only [pA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast
  nlinarith

/-- **No point of `ℤ[√2]/2` is normal for system A.**  If the digit frequencies of an orbit
converge to the Lebesgue weights, the orbit repeats.  (A repeating orbit is eventually periodic,
and a periodic orbit is not Lebesgue-generic.)

English proof: `not_injective_of_negative_drift` with `driftA_neg` and `stepA_mem`. -/
theorem systemA_not_generic (z : Zsqrtd 2) (h0 : 0 ≤ σ₁ z) (h2 : σ₁ z < 2)
    (hfreq : ∀ j, Tendsto
      (fun n : ℕ => (((Finset.range n).filter (fun m => digitA (stepA^[m] z) = j)).card : ℝ) / n)
      atTop (𝓝 (pA j))) :
    ¬ Injective (fun n => stepA^[n] z) := by
  have hmem : ∀ n, 0 ≤ σ₁ (stepA^[n] z) ∧ σ₁ (stepA^[n] z) < 2 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h2⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact stepA_mem _ ih.1 ih.2
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have hhi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt'] <;> norm_num
  refine not_injective_of_negative_drift γA cA (fun n => digitA (stepA^[n] z))
    (fun n => stepA^[n] z) 2 ?_ ?_ ?_ pA hfreq driftA_neg
  · intro j; fin_cases j <;> simp [γA, σ₂] <;> linarith
  · intro n; rw [Function.iterate_succ_apply']; rfl
  · intro n; exact abs_le.2 ⟨by linarith [(hmem n).1], (hmem n).2.le⟩

/-- **Open node: finite expansions in system A** ("Collatz in `ℤ[√2]`").  Every scaled point of
`[0, 2)` reaches `0`.

Conjectural (numerics only): all 424 irrational points `a + b √2` in `[0, 2)` with
`|a|, |b| ≤ 150` reach `0` exactly within 200000 steps (`experiments/conjugate_drift/gls2.py`).
The conjugate performs a walk with negative drift on a lattice; no proof mechanism is known. -/
def FiniteExpansionsA : Prop :=
  ∀ z : Zsqrtd 2, 0 ≤ σ₁ z → σ₁ z < 2 → ∃ n, stepA^[n] z = 0

/-! ## System B: slopes `2 + √2`, `√2` (the "Borel regime") -/

/-- Slopes of system B.  Conjugates: `2 - √2 ≈ 0.586`, `-√2`. -/
def γB : Fin 2 → Zsqrtd 2 := ![⟨2, 1⟩, ⟨0, 1⟩]

/-- Offsets of system B in the scaled coordinate (`x ↦ √2 x - √2 + 1` becomes `z ↦ √2 z - (2√2 - 2)`). -/
def cB : Fin 2 → Zsqrtd 2 := ![0, ⟨-2, 2⟩]

/-- The digit of a scaled point: branch cut at `2 - √2` (i.e. `1 - 1/√2`). -/
noncomputable def digitB (z : Zsqrtd 2) : Fin 2 :=
  if σ₁ z < 2 - Real.sqrt 2 then 0 else 1

/-- One step of system B. -/
noncomputable def stepB (z : Zsqrtd 2) : Zsqrtd 2 := γB (digitB z) * z - cB (digitB z)

/-- Lebesgue weights of system B: `1 - 1/√2`, `1/√2`. -/
noncomputable def pB : Fin 2 → ℝ := ![1 - 1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- **Open node: the Borel-regime conjecture for system B.**  Every non-repeating orbit of a
scaled point of `[0, 2)` has digit frequencies converging to the Lebesgue weights (the first
rung of genericity).  The Lebesgue-average conjugate exponent is `+0.088`.

Conjectural (numerics only): of 169 points with `|a|, |b| ≤ 60`, 92 fall into cycles of
length 1, 3, 10 or 23 and 77 escape; one escaping orbit has second-digit frequency `0.70716`
against `1/√2 = 0.70711` at 300000 steps. -/
def BorelRegimeB : Prop :=
  ∀ z : Zsqrtd 2, 0 ≤ σ₁ z → σ₁ z < 2 → Injective (fun n => stepB^[n] z) →
    ∀ j, Tendsto
      (fun n : ℕ => (((Finset.range n).filter (fun m => digitB (stepB^[m] z) = j)).card : ℝ) / n)
      atTop (𝓝 (pB j))

/-- System B maps `[0, 2)` to itself. -/
theorem stepB_mem (z : Zsqrtd 2) (h0 : 0 ≤ σ₁ z) (h2 : σ₁ z < 2) :
    0 ≤ σ₁ (stepB z) ∧ σ₁ (stepB z) < 2 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr0 := Real.sqrt_nonneg 2
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have hhi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt'] <;> norm_num
  unfold stepB digitB
  split_ifs with ha <;> simp only [σ₁_mul, σ₁_sub, γB, cB] <;> simp [σ₁] at * <;>
    (have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
     have hr0 := Real.sqrt_nonneg 2
     constructor <;> nlinarith)

/-- In system B a non-repeating orbit keeps the second digit at lower frequency at least
`log (1 / (2 - √2)) / log (√2 / (2 - √2)) ≈ 0.607`, stated as the drift inequality.

English proof: `drift_nonneg` for `γB`, `cB`. -/
theorem systemB_drift (z : Zsqrtd 2) (h0 : 0 ≤ σ₁ z) (h2 : σ₁ z < 2)
    (hinj : Injective (fun n => stepB^[n] z)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      -(ε * n) ≤ ∑ m ∈ Finset.range n, Real.log |σ₂ (γB (digitB (stepB^[m] z)))| := by
  have hmem : ∀ n, 0 ≤ σ₁ (stepB^[n] z) ∧ σ₁ (stepB^[n] z) < 2 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h2⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact stepB_mem _ ih.1 ih.2
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have hhi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt'] <;> norm_num
  refine drift_nonneg γB cB (fun n => digitB (stepB^[n] z)) (fun n => stepB^[n] z) 2 ?_ ?_ ?_ hinj
  · intro j; fin_cases j <;> simp [γB, σ₂] <;> linarith
  · intro n; rw [Function.iterate_succ_apply']; rfl
  · intro n; exact abs_le.2 ⟨by linarith [(hmem n).1], (hmem n).2.le⟩

end NormalNumbers.ConjugateDrift
