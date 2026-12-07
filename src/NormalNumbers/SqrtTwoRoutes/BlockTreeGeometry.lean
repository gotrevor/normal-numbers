/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicSound

/-!
# Geometry of a two-block Cantor tree

Fix `p U U' : ℕ` with `2 ≤ p`, `U < U'` and `U' + 2 ≤ 2 ^ p`, and write `b = 2 ^ p`.  A path
`f : ℕ → Bool` picks the block `blk U U' f k = if f k then U' else U` at depth `k`, and has value
`val p U U' f = PeriodicSound.blockReal p (blk U U' f) = Σ_k blk f k / b^(k+1)`.

* `val_mem`: the cylinder of depth `m` containing `f` lies in
  `[pfx f m + U / ((b-1) b^m), pfx f m + U' / ((b-1) b^m)]`, where `pfx f m` is the sum of the
  first `m` terms.
* `abs_val_sub_le`: two paths that agree below `m` are within `cylLen p U U' m = (U'-U)/((b-1) b^m)`.
* `val_sep`: two paths whose first difference is at depth `k₀` are at least
  `(U'-U)(b-3)/((b-1) b^(k₀+1))` apart (`val_sep_sharp` gives the `(b-2)` constant).
* `prefix_eq_of_close`: paths closer than `(U'-U)(b-3)/((b-1) b^m)` agree below `m`.
* `pfx_congr`: the prefix sum depends only on the prefix.

Weight: this is geometry for a counting construction, an S-unit Ridout-compatible floor witness.
It says nothing about `√2` by itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.BlockTreeGeometry

open PeriodicSound

/-- The block chosen at depth `k` by the path `f`. -/
def blk (U U' : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ := if f k then U' else U

/-- The value of the path `f`: the block real of its blocks. -/
noncomputable def val (p U U' : ℕ) (f : ℕ → Bool) : ℝ := blockReal p (blk U U' f)

/-- The sum of the first `m` terms of `val p U U' f`. -/
noncomputable def pfx (p U U' : ℕ) (f : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (blk U U' f k : ℝ) / (2 ^ p) ^ (k + 1)

/-- The length `(U' - U) / ((b - 1) b^m)` of a depth-`m` cylinder. -/
noncomputable def cylLen (p U U' m : ℕ) : ℝ := ((U' : ℝ) - U) / ((2 ^ p - 1) * (2 ^ p) ^ m)

variable {p U U' : ℕ}

theorem blk_le (hUU' : U ≤ U') (f : ℕ → Bool) (k : ℕ) : blk U U' f k ≤ U' := by
  unfold blk; split <;> omega

theorem le_blk (hUU' : U ≤ U') (f : ℕ → Bool) (k : ℕ) : U ≤ blk U U' f k := by
  unfold blk; split <;> omega

theorem blk_add_two_le (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) (f : ℕ → Bool) (k : ℕ) :
    blk U U' f k + 2 ≤ 2 ^ p := by
  have := blk_le hUU' f k; omega

/-- **Prefix determines the prefix sum.** -/
theorem pfx_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    pfx p U U' f m = pfx p U U' g m := by
  unfold pfx
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [blk, h k hk]

/-- The tail geometric sum: `Σ_j c / b^(j+m+1) = c / ((b-1) b^m)`. -/
theorem tsum_tail_geom (hp : 1 ≤ p) (c : ℝ) (m : ℕ) :
    ∑' j : ℕ, c / (2 ^ p : ℝ) ^ (j + m + 1) = c / ((2 ^ p - 1) * (2 ^ p) ^ m) := by
  have hb : (0 : ℝ) < 2 ^ p := by positivity
  have h1 := two_pow_gt_one hp
  have hterm : ∀ j : ℕ, c / (2 ^ p : ℝ) ^ (j + m + 1) = c / (2 ^ p) ^ m / (2 ^ p) ^ (j + 1) := by
    intro j
    rw [div_div, ← pow_add]; congr 2; ring
  simp_rw [hterm]
  rw [tsum_geom_c hp, div_div, mul_comm ((2 : ℝ) ^ p - 1)]

theorem summable_tail_geom (hp : 1 ≤ p) (c : ℝ) (m : ℕ) :
    Summable fun j : ℕ => c / (2 ^ p : ℝ) ^ (j + m + 1) := by
  have hterm : ∀ j : ℕ, c / (2 ^ p : ℝ) ^ (j + m + 1) = c / (2 ^ p) ^ m / (2 ^ p) ^ (j + 1) := by
    intro j
    rw [div_div, ← pow_add]; congr 2; ring
  simp_rw [hterm]
  exact summable_geom_c hp _

/-- `val` splits into the prefix sum plus the tail. -/
theorem val_eq_pfx_add_tail (hp : 1 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p)
    (f : ℕ → Bool) (m : ℕ) :
    val p U U' f = pfx p U U' f m +
      ∑' j : ℕ, (blk U U' f (j + m) : ℝ) / (2 ^ p) ^ (j + m + 1) := by
  have hs := (summable_block hp (blk_add_two_le hUU' hU' f)).sum_add_tsum_nat_add m
  unfold val blockReal pfx
  rw [← hs]

/-- **Cylinder containment**: `val f` lies in the depth-`m` cylinder of its prefix. -/
theorem val_mem (hp : 1 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) (f : ℕ → Bool) (m : ℕ) :
    pfx p U U' f m + U / ((2 ^ p - 1) * (2 ^ p) ^ m) ≤ val p U U' f ∧
      val p U U' f ≤ pfx p U U' f m + U' / ((2 ^ p - 1) * (2 ^ p) ^ m) := by
  have hb : (0 : ℝ) < 2 ^ p := by positivity
  have hsum : Summable fun j : ℕ => (blk U U' f (j + m) : ℝ) / (2 ^ p) ^ (j + m + 1) := by
    refine (summable_tail_geom hp (U' : ℝ) m).of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have : (blk U U' f (j + m) : ℝ) ≤ U' := by exact_mod_cast blk_le hUU' f _
    gcongr
  rw [val_eq_pfx_add_tail hp hUU' hU' f m, ← tsum_tail_geom hp, ← tsum_tail_geom hp]
  constructor
  · gcongr 1
    refine (summable_tail_geom hp _ m).tsum_le_tsum (fun j => ?_) hsum
    have : (U : ℝ) ≤ blk U U' f (j + m) := by exact_mod_cast le_blk hUU' f _
    gcongr
  · gcongr 1
    refine hsum.tsum_le_tsum (fun j => ?_) (summable_tail_geom hp _ m)
    have : (blk U U' f (j + m) : ℝ) ≤ U' := by exact_mod_cast blk_le hUU' f _
    gcongr

/-- Two paths agreeing below `m` lie within one cylinder length of each other. -/
theorem abs_val_sub_le (hp : 1 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) {f g : ℕ → Bool}
    {m : ℕ} (h : ∀ k < m, f k = g k) :
    |val p U U' f - val p U U' g| ≤ cylLen p U U' m := by
  have hf := val_mem hp hUU' hU' f m
  have hg := val_mem hp hUU' hU' g m
  rw [pfx_congr h] at hf
  have e : cylLen p U U' m =
      U' / ((2 ^ p - 1) * (2 ^ p) ^ m) - U / ((2 ^ p - 1) * (2 ^ p) ^ m) := by
    unfold cylLen; rw [sub_div]
  rw [e, abs_le]
  constructor <;> linarith [hf.1, hf.2, hg.1, hg.2]

/-- One-sided separation, when `f` takes `U'` and `g` takes `U` at the first difference. -/
theorem val_sep_aux (hp : 2 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) {f g : ℕ → Bool}
    {k₀ : ℕ} (h : ∀ k < k₀, f k = g k) (hf : f k₀ = true) (hg : g k₀ = false) :
    ((U' : ℝ) - U) * (2 ^ p - 2) / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) ≤
      val p U U' f - val p U U' g := by
  have hp1 : 1 ≤ p := by omega
  have h1 := two_pow_gt_one hp1
  have hb : (0 : ℝ) < 2 ^ p := by positivity
  have hF := (val_mem hp1 hUU' hU' f (k₀ + 1)).1
  have hG := (val_mem hp1 hUU' hU' g (k₀ + 1)).2
  have hpf : pfx p U U' f (k₀ + 1) - pfx p U U' g (k₀ + 1) = ((U' : ℝ) - U) / (2 ^ p) ^ (k₀ + 1) := by
    unfold pfx
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := pfx_congr (p := p) (U := U) (U' := U') h
    unfold pfx at this
    rw [this, add_sub_add_left_eq_sub]
    simp only [blk, hf, hg, if_true, Bool.false_eq_true, if_false]
    rw [sub_div]
  have hbm : (0 : ℝ) < (2 ^ p) ^ (k₀ + 1) := by positivity
  have hb1 : (0 : ℝ) < 2 ^ p - 1 := by linarith
  have key : ((U' : ℝ) - U) * (2 ^ p - 2) / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) =
      ((U' : ℝ) - U) / (2 ^ p) ^ (k₀ + 1) + U / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) -
        U' / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) := by
    field_simp; ring
  rw [key]; linarith

/-- **Separation**, with the sharp constant `b - 2`. -/
theorem val_sep_sharp (hp : 2 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) {f g : ℕ → Bool}
    {k₀ : ℕ} (h : ∀ k < k₀, f k = g k) (hne : f k₀ ≠ g k₀) :
    ((U' : ℝ) - U) * (2 ^ p - 2) / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) ≤
      |val p U U' f - val p U U' g| := by
  cases hf : f k₀ with
  | true =>
    have hg : g k₀ = false := by cases hg : g k₀ <;> simp_all
    exact (val_sep_aux hp hUU' hU' h hf hg).trans (le_abs_self _)
  | false =>
    have hg : g k₀ = true := by cases hg : g k₀ <;> simp_all
    rw [abs_sub_comm]
    exact (val_sep_aux hp hUU' hU' (fun k hk => (h k hk).symm) hg hf).trans (le_abs_self _)

/-- **Separation**: paths whose first difference is at depth `k₀` are
`(U' - U)(b - 3) / ((b - 1) b^(k₀+1))` apart. -/
theorem val_sep (hp : 2 ≤ p) (hUU' : U ≤ U') (hU' : U' + 2 ≤ 2 ^ p) {f g : ℕ → Bool}
    {k₀ : ℕ} (h : ∀ k < k₀, f k = g k) (hne : f k₀ ≠ g k₀) :
    ((U' : ℝ) - U) * (2 ^ p - 3) / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) ≤
      |val p U U' f - val p U U' g| := by
  refine le_trans ?_ (val_sep_sharp hp hUU' hU' h hne)
  have hb : (0 : ℝ) < 2 ^ p := by positivity
  have h1 := two_pow_gt_one (p := p) (by omega)
  have hUU'r : (U : ℝ) ≤ U' := by exact_mod_cast hUU'
  gcongr
  · nlinarith

/-- **Close paths share a prefix**: if `|val f - val g| < (U' - U)(b - 3) / ((b - 1) b^m)`
then `f` and `g` agree below `m`. -/
theorem prefix_eq_of_close (hp : 2 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p)
    {f g : ℕ → Bool} {m : ℕ}
    (hclose : |val p U U' f - val p U U' g| <
      ((U' : ℝ) - U) * (2 ^ p - 3) / ((2 ^ p - 1) * (2 ^ p) ^ m)) :
    ∀ k < m, f k = g k := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ k, f k ≠ g k := let ⟨k, _, hk⟩ := hcon; ⟨k, hk⟩
  obtain ⟨k, hkm, hk⟩ := hcon
  set k₀ := Nat.find hex with hk₀
  have hk₀k : k₀ ≤ k := Nat.find_min' hex hk
  have hmin : ∀ j < k₀, f j = g j := fun j hj => by
    have := Nat.find_min hex hj; push Not at this; exact this
  have hsep := val_sep hp hUU'.le hU' hmin (Nat.find_spec hex)
  have h1 := two_pow_gt_one (p := p) (by omega)
  have hb4 : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hUU'r : (U : ℝ) < U' := by exact_mod_cast hUU'
  have hmono : ((U' : ℝ) - U) * (2 ^ p - 3) / ((2 ^ p - 1) * (2 ^ p) ^ m) ≤
      ((U' : ℝ) - U) * (2 ^ p - 3) / ((2 ^ p - 1) * (2 ^ p) ^ (k₀ + 1)) := by
    have hnum : (0 : ℝ) ≤ ((U' : ℝ) - U) * (2 ^ p - 3) := by
      apply mul_nonneg <;> linarith
    apply div_le_div_of_nonneg_left hnum (by positivity)
    gcongr
    · linarith
    · omega
  linarith

end NormalNumbers.SqrtTwoRoutes.BlockTreeGeometry
