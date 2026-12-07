/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BlockTreeGeometry
import NormalNumbers.SqrtTwoRoutes.PathCounting

/-!
# A `{2,3}`-grid lower bound for points of a two-block Cantor tree

Fix `p U U' Q j₀ : ℕ` and write `b = 2 ^ p`.  A path `f : ℕ → Bool` gives the point
`x f = (j₀ + val p U U' f) / Q`, where `val` is the block-tree value of
`NormalNumbers.SqrtTwoRoutes.BlockTreeGeometry`.

**Scope.**  `exists_sunit_grid_lower` proves: if `3 ≤ p`, `U < U'`, `U' + 2 ≤ 2 ^ p`,
`0 < Q` and `Q (b - 1) < 2 b (U' - U)` (one cylinder of depth `0`, measured in `x`-units, is longer
than `1 / (2 b)`), then some path `f` makes `x f` irrational and satisfies, for all `a c : ℕ` and
`P : ℤ`,
`1 / (8 · 64 ^ p) / (2^a 3^c (a + c + 2) ^ (4 p)) ≤ |x f - P / (2^a 3^c)|`.
That is: `x f` is irrational and obeys a denominator-only lower bound on the grid `q = 2^a 3^c`, with
the explicit constant `C = 1 / (8 · 64 ^ p)` and the explicit log-power `K = 4 p`.  It says nothing
about other denominators, about `p`-adic conditions on the numerator `P`, or about membership in the
set `Bad` of badly approximable numbers.

The proof is a counting argument on the binary tree of paths
(`PathCounting.exists_path_avoiding`).  Event `2 j` is the S-unit pair `(a, c) = Nat.unpair j`
with `q = 2^a 3^c`: at the first depth `n` where a cylinder is at most `1 / (2q)` long, at most one
`P / q` is reachable, so at most `2 ^ n` prefixes of length `n + l(a, c)` come within
`r = 1 / (8 q b^l)` of some `P / q`; their weight is at most `2 ^ (-l)`.  Event `2 k + 1`
excludes the `k`-th rational (one prefix of length `k + 4`).  The weights sum to at most `3 / 8`.

Weight: this is the counting core of a construction showing that a Ridout-type `{2,3}` lower bound
does not by itself prevent a point from lying in a word-avoiding Cantor set.  It says nothing about
`√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SUnitTree

open BlockTreeGeometry PathCounting Finset

/-! ### Spoiled-prefix sets -/

open Classical in
/-- The length-`d` prefixes of the paths satisfying `B`. -/
noncomputable def spoil (d : ℕ) (B : (ℕ → Bool) → Prop) : Finset (List Bool) :=
  ((univ : Finset (Fin d → Bool)).filter
    (fun h => ∃ g : ℕ → Bool, (∀ k : Fin d, g k = h k) ∧ B g)).image List.ofFn

lemma pre_mem_spoil {d : ℕ} {B : (ℕ → Bool) → Prop} {f : ℕ → Bool} (hf : B f) :
    pre f d ∈ spoil d B := by
  classical
  unfold spoil pre
  refine Finset.mem_image.mpr ⟨fun k => f k, ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨mem_univ _, f, fun _ => rfl, hf⟩

lemma length_of_mem_spoil {d : ℕ} {B : (ℕ → Bool) → Prop} {w : List Bool}
    (hw : w ∈ spoil d B) : w.length = d := by
  classical
  unfold spoil at hw
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hw
  exact List.length_ofFn

/-- If any two `B`-paths agreeing below `n` agree below `d`, at most `2 ^ n` prefixes are
spoiled. -/
lemma card_spoil_le {d n : ℕ} (hnd : n ≤ d) {B : (ℕ → Bool) → Prop}
    (hB : ∀ g₁ g₂, B g₁ → B g₂ → (∀ k < n, g₁ k = g₂ k) → ∀ k < d, g₁ k = g₂ k) :
    (spoil d B).card ≤ 2 ^ n := by
  classical
  unfold spoil
  refine (card_image_le).trans ?_
  have hcard : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [← hcard]
  refine card_le_card_of_injOn (fun h (k : Fin n) => h ⟨k, by omega⟩)
    (fun _ _ => mem_univ _) ?_
  intro h₁ hh₁ h₂ hh₂ heq
  obtain ⟨g₁, hg₁, hB₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2
  obtain ⟨g₂, hg₂, hB₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2
  have hagree : ∀ k < n, g₁ k = g₂ k := by
    intro k hk
    have e := congrFun heq ⟨k, hk⟩
    calc g₁ k = h₁ ⟨k, by omega⟩ := hg₁ ⟨k, by omega⟩
      _ = h₂ ⟨k, by omega⟩ := e
      _ = g₂ k := (hg₂ ⟨k, by omega⟩).symm
  have hall := hB g₁ g₂ hB₁ hB₂ hagree
  funext ⟨k, hk⟩
  calc h₁ ⟨k, hk⟩ = g₁ k := (hg₁ ⟨k, hk⟩).symm
    _ = g₂ k := hall k hk
    _ = h₂ ⟨k, hk⟩ := hg₂ ⟨k, hk⟩

/-! ### Geometry in `x`-units -/

variable {p U U' Q j₀ : ℕ}

/-- The point `x f = (j₀ + val f) / Q`. -/
noncomputable def xpt (p U U' Q j₀ : ℕ) (f : ℕ → Bool) : ℝ := ((j₀ : ℝ) + val p U U' f) / Q

lemma xpt_sub (f g : ℕ → Bool) :
    xpt p U U' Q j₀ f - xpt p U U' Q j₀ g = (val p U U' f - val p U U' g) / Q := by
  unfold xpt; ring

lemma cylLen_add (m l : ℕ) : cylLen p U U' (m + l) = cylLen p U U' m / (2 ^ p) ^ l := by
  rw [cylLen, cylLen, pow_add, div_div, mul_assoc]

lemma cylLen_nonneg (hp : 1 ≤ p) (hUU' : U ≤ U') (m : ℕ) : 0 ≤ cylLen p U U' m := by
  have h1 := PeriodicSound.two_pow_gt_one hp
  have : (U : ℝ) ≤ U' := by exact_mod_cast hUU'
  unfold cylLen
  apply div_nonneg (by linarith)
  apply mul_nonneg (by linarith) (by positivity)

lemma exists_short (hp : 1 ≤ p) (hQ : 0 < Q) (q : ℝ) :
    ∃ n, 2 * q * cylLen p U U' n ≤ Q := by
  have h1 := PeriodicSound.two_pow_gt_one hp
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * q * cylLen p U U' 0 / Q) h1
  refine ⟨n, ?_⟩
  have e := cylLen_add (p := p) (U := U) (U' := U') 0 n
  rw [zero_add] at e
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hQr] at hn
  linarith

open Classical in
/-- The first depth at which a cylinder has length at most `1 / (2 q)` in `x`-units. -/
noncomputable def nq (p U U' Q : ℕ) (q : ℝ) : ℕ :=
  if h : ∃ n, 2 * q * cylLen p U U' n ≤ Q then Nat.find h else 0

lemma nq_spec (hp : 1 ≤ p) (hQ : 0 < Q) (q : ℝ) :
    2 * q * cylLen p U U' (nq p U U' Q q) ≤ Q := by
  classical
  have hex := exists_short (U := U) (U' := U') hp hQ q
  unfold nq
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma nq_lower (hp : 1 ≤ p) (hUU' : U ≤ U') (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U)) {q : ℝ} (hq : 1 ≤ q) :
    (Q : ℝ) < 2 * 2 ^ p * q * cylLen p U U' (nq p U U' Q q) := by
  classical
  have h1 := PeriodicSound.two_pow_gt_one hp
  have hex := exists_short (U := U) (U' := U') hp hQ q
  unfold nq
  rw [dif_pos hex]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    have hc0 := cylLen_nonneg hp hUU' 0
    have e : cylLen p U U' 0 * (2 ^ p - 1) = (U' : ℝ) - U := by
      have hb1 : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
      unfold cylLen
      field_simp
    have hlt : (Q : ℝ) < 2 * 2 ^ p * cylLen p U U' 0 := by
      have hb1 : (0 : ℝ) < 2 ^ p - 1 := by linarith
      nlinarith
    nlinarith
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at hmin
    rw [hk]
    have e := cylLen_add (p := p) (U := U) (U' := U') k 1
    rw [pow_one] at e
    have hb : (0 : ℝ) < 2 ^ p := by positivity
    have e' : cylLen p U U' k = 2 ^ p * cylLen p U U' (k + 1) := by
      rw [e]; field_simp
    rw [e'] at hmin
    linarith

/-! ### S-unit events -/

/-- Two paths within `1 / (8 q b^l)` of `{2,3}`-fractions `P / q`, agreeing below `nq q`, agree
below `nq q + l`. -/
theorem sunit_sep (hp : 3 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U))
    {q : ℝ} (hq : 1 ≤ q) (l : ℕ) {g₁ g₂ : ℕ → Bool} {P₁ P₂ : ℤ}
    (h₁ : |xpt p U U' Q j₀ g₁ - P₁ / q| < 1 / (8 * q * (2 ^ p) ^ l))
    (h₂ : |xpt p U U' Q j₀ g₂ - P₂ / q| < 1 / (8 * q * (2 ^ p) ^ l))
    (hpre : ∀ k < nq p U U' Q q, g₁ k = g₂ k) :
    ∀ k < nq p U U' Q q + l, g₁ k = g₂ k := by
  have hp1 : 1 ≤ p := by omega
  have hb8 : (8 : ℝ) ≤ 2 ^ p := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < q := by linarith
  set n := nq p U U' Q q with hn
  set c := cylLen p U U' n with hc
  have hc0 : 0 ≤ c := cylLen_nonneg hp1 hUU'.le n
  have hspec : 2 * q * c ≤ Q := nq_spec hp1 hQ q
  have hlow : (Q : ℝ) < 2 * 2 ^ p * q * c := nq_lower hp1 hUU'.le hQ hL0 hq
  set B : ℝ := (2 ^ p) ^ l with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ (by linarith)
  set r : ℝ := 1 / (8 * q * B) with hr
  set u : ℝ := 1 / q with hu
  have hu0 : 0 < u := by positivity
  have hr8 : r ≤ u / 8 := by
    rw [hr, hu, div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hvd : |val p U U' g₁ - val p U U' g₂| ≤ c := abs_val_sub_le hp1 hUU'.le hU' hpre
  have hxd : |xpt p U U' Q j₀ g₁ - xpt p U U' Q j₀ g₂| ≤ u / 2 := by
    rw [xpt_sub, abs_div, abs_of_pos hQr, div_le_iff₀ hQr]
    have : c ≤ u / 2 * Q := by
      rw [hu]
      field_simp
      linarith
    linarith
  have hP : P₁ = P₂ := by
    have a1 := abs_lt.mp h₁
    have a2 := abs_lt.mp h₂
    have a3 := abs_le.mp hxd
    have hlt1 : ((P₁ : ℝ) - P₂) / q < 1 / q := by
      rw [sub_div]; linarith
    have hlt2 : ((P₂ : ℝ) - P₁) / q < 1 / q := by
      rw [sub_div]; linarith
    have b1 := (div_lt_div_iff_of_pos_right hq0).mp hlt1
    have b2 := (div_lt_div_iff_of_pos_right hq0).mp hlt2
    have c1 : P₁ - P₂ < 1 := by exact_mod_cast b1
    have c2 : P₂ - P₁ < 1 := by exact_mod_cast b2
    omega
  subst hP
  have hx2 : |xpt p U U' Q j₀ g₁ - xpt p U U' Q j₀ g₂| < 2 * r := by
    have a1 := abs_lt.mp h₁
    have a2 := abs_lt.mp h₂
    rw [abs_lt]; constructor <;> linarith
  have hthr : ((U' : ℝ) - U) * (2 ^ p - 3) / ((2 ^ p - 1) * (2 ^ p) ^ (n + l)) =
      (2 ^ p - 3) * c / B := by
    rw [hc, hB, mul_div_assoc ((2 : ℝ) ^ p - 3), ← cylLen_add, cylLen]
    ring
  have hkey : (Q : ℝ) ≤ 4 * q * (2 ^ p - 3) * c := by
    have : 0 ≤ (2 ^ p - 6) * (q * c) := mul_nonneg (by linarith) (mul_nonneg hq0.le hc0)
    nlinarith
  refine prefix_eq_of_close (by omega) hUU' hU' ?_
  rw [hthr]
  calc |val p U U' g₁ - val p U U' g₂|
      = Q * |xpt p U U' Q j₀ g₁ - xpt p U U' Q j₀ g₂| := by
        rw [xpt_sub, abs_div, abs_of_pos hQr]; field_simp
    _ < Q * (2 * r) := by gcongr
    _ ≤ (2 ^ p - 3) * c / B := by
        rw [hr, mul_div_assoc', le_div_iff₀ (by positivity)]
        field_simp
        nlinarith

/-- Two paths with the same value `ρ` agree everywhere. -/
theorem rat_sep (hp : 3 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q) {ρ : ℝ}
    {g₁ g₂ : ℕ → Bool} (h₁ : xpt p U U' Q j₀ g₁ = ρ) (h₂ : xpt p U U' Q j₀ g₂ = ρ) (d : ℕ) :
    ∀ k < d, g₁ k = g₂ k := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hb8 : (8 : ℝ) ≤ 2 ^ p := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hUU'r : (U : ℝ) < U' := by exact_mod_cast hUU'
  have hv : val p U U' g₁ - val p U U' g₂ = 0 := by
    have e := xpt_sub (p := p) (U := U) (U' := U') (Q := Q) (j₀ := j₀) g₁ g₂
    rw [h₁, h₂, sub_self] at e
    have := (div_eq_zero_iff.mp e.symm).resolve_right hQr.ne'
    exact this
  refine prefix_eq_of_close (by omega) hUU' hU' ?_
  rw [hv, abs_zero]
  apply div_pos
  · apply mul_pos <;> linarith
  · apply mul_pos (by linarith) (by positivity)

/-! ### Weights -/

/-- `λ t = 2 log₂ (t + 2) + 3`, so `2 (t+1)(t+2) ≤ 2^λ(t) ≤ 8 (t+2)^2`. -/
def lam (t : ℕ) : ℕ := 2 * Nat.log 2 (t + 2) + 3

lemma two_pow_lam (t : ℕ) : 2 ^ lam t = 8 * (2 ^ Nat.log 2 (t + 2)) ^ 2 := by
  unfold lam
  rw [show 2 * Nat.log 2 (t + 2) + 3 = Nat.log 2 (t + 2) * 2 + 3 by ring, pow_add, pow_mul]
  ring

lemma lam_lower (t : ℕ) : 2 * (t + 1) * (t + 2) ≤ 2 ^ lam t := by
  rw [two_pow_lam]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (t + 2)
  rw [pow_succ] at h
  set m := 2 ^ Nat.log 2 (t + 2)
  nlinarith

lemma lam_upper (t : ℕ) : 2 ^ lam t ≤ 8 * (t + 2) ^ 2 := by
  rw [two_pow_lam]
  have h := Nat.pow_log_le_self 2 (show t + 2 ≠ 0 by omega)
  gcongr

lemma sum_lam_le (N : ℕ) :
    ∑ t ∈ range N, (1 : ℝ) / 2 ^ lam t ≤ 1 / 2 - 1 / (2 * (N + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hl : (2 * ((N : ℝ) + 1) * (N + 2)) ≤ 2 ^ lam N := by exact_mod_cast lam_lower N
    have h2 : (1 : ℝ) / 2 ^ lam N ≤ 1 / (2 * ((N : ℝ) + 1) * (N + 2)) :=
      one_div_le_one_div_of_le (by positivity) hl
    have e : (1 : ℝ) / 2 - 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1) * (N + 2)) =
        1 / 2 - 1 / (2 * (((N + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    linarith

lemma sum_lam_le_half (N : ℕ) : ∑ t ∈ range N, (1 : ℝ) / 2 ^ lam t ≤ 1 / 2 := by
  have := sum_lam_le N
  have : (0 : ℝ) ≤ 1 / (2 * (N + 1)) := by positivity
  linarith

lemma sum_geom_le (N : ℕ) : ∑ k ∈ range N, (1 : ℝ) / 2 ^ (k + 4) ≤ 1 / 8 - 1 / 2 ^ (N + 3) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have e : (1 : ℝ) / 8 - 1 / 2 ^ (N + 3) + 1 / 2 ^ (N + 4) = 1 / 8 - 1 / 2 ^ (N + 1 + 3) := by
      rw [show N + 1 + 3 = N + 4 by ring, pow_succ (2 : ℝ) (N + 3)]
      field_simp
      ring
    linarith

lemma sum_range_two_mul (w : ℕ → ℝ) (I : ℕ) :
    ∑ i ∈ range (2 * I), w i = ∑ j ∈ range I, (w (2 * j) + w (2 * j + 1)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [show 2 * (I + 1) = 2 * I + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The pair-indexed weights `u a · u c` summed over `j < I` via `Nat.unpair`. -/
lemma sum_unpair_le (I : ℕ) :
    ∑ j ∈ range I, ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2) ≤
      1 / 4 := by
  set F : ℕ × ℕ → ℝ := fun z => ((1 : ℝ) / 2 ^ lam z.1) * (1 / 2 ^ lam z.2) with hF
  have hinj : Set.InjOn Nat.unpair (range I : Set ℕ) := by
    intro x _ y _ hxy
    rw [← Nat.pair_unpair x, ← Nat.pair_unpair y, hxy]
  have e1 : ∑ j ∈ range I, ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2)
      = ∑ z ∈ (range I).image Nat.unpair, F z := by
    rw [sum_image hinj]
  have hsub : (range I).image Nat.unpair ⊆ range I ×ˢ range I := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hjI := Finset.mem_range.mp hj
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Nat.unpair_left_le j; omega),
      Finset.mem_range.mpr (by have := Nat.unpair_right_le j; omega)⟩
  have e2 : ∑ z ∈ range I ×ˢ range I, F z =
      (∑ a ∈ range I, (1 : ℝ) / 2 ^ lam a) * ∑ c ∈ range I, (1 : ℝ) / 2 ^ lam c := by
    rw [sum_product, sum_mul_sum]
  rw [e1]
  calc ∑ z ∈ (range I).image Nat.unpair, F z ≤ ∑ z ∈ range I ×ˢ range I, F z :=
        sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity)
    _ = _ := e2
    _ ≤ 1 / 2 * (1 / 2) := by
        apply mul_le_mul (sum_lam_le_half I) (sum_lam_le_half I)
          (sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 1 / 4 := by norm_num

/-! ### The events -/

/-- The `{2,3}`-unit `2^a 3^c`. -/
noncomputable def qq (a c : ℕ) : ℝ := 2 ^ a * 3 ^ c

/-- The extra depth `l(a, c) = λ a + λ c` for the S-unit event `(a, c)`. -/
def ll (a c : ℕ) : ℕ := lam a + lam c

/-- The exclusion radius `1 / (8 q b^l)` for the S-unit event `(a, c)`. -/
noncomputable def rr (p a c : ℕ) : ℝ := 1 / (8 * qq a c * (2 ^ p) ^ ll a c)

lemma one_le_qq (a c : ℕ) : 1 ≤ qq a c :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

/-- Depth of the S-unit event `j` (pair `Nat.unpair j`). -/
noncomputable def dS (p U U' Q j : ℕ) : ℕ :=
  nq p U U' Q (qq (Nat.unpair j).1 (Nat.unpair j).2) + ll (Nat.unpair j).1 (Nat.unpair j).2

/-- Spoiled prefixes of the S-unit event `j`. -/
noncomputable def SS (p U U' Q j₀ j : ℕ) : Finset (List Bool) :=
  spoil (dS p U U' Q j) fun g => ∃ P : ℤ,
    |xpt p U U' Q j₀ g - P / qq (Nat.unpair j).1 (Nat.unpair j).2| < rr p (Nat.unpair j).1
      (Nat.unpair j).2

/-- Spoiled prefixes of the rational event `k`. -/
noncomputable def SR (p U U' Q j₀ k : ℕ) : Finset (List Bool) :=
  spoil (k + 4) fun g => xpt p U U' Q j₀ g = ((Denumerable.ofNat ℚ k : ℚ) : ℝ)

/-- Interleaved depths. -/
noncomputable def dd (p U U' Q i : ℕ) : ℕ := if i % 2 = 0 then dS p U U' Q (i / 2) else i / 2 + 4

/-- Interleaved spoiled sets. -/
noncomputable def Sev (p U U' Q j₀ i : ℕ) : Finset (List Bool) :=
  if i % 2 = 0 then SS p U U' Q j₀ (i / 2) else SR p U U' Q j₀ (i / 2)

lemma dd_even (j : ℕ) : dd p U U' Q (2 * j) = dS p U U' Q j := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [dd, h1, h2, if_true]

lemma dd_odd (k : ℕ) : dd p U U' Q (2 * k + 1) = k + 4 := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [dd, h1, h2]
  rfl

lemma Sev_even (j : ℕ) : Sev p U U' Q j₀ (2 * j) = SS p U U' Q j₀ j := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [Sev, h1, h2, if_true]

lemma Sev_odd (k : ℕ) : Sev p U U' Q j₀ (2 * k + 1) = SR p U U' Q j₀ k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [Sev, h1, h2]
  rfl

lemma length_Sev (i : ℕ) : ∀ w ∈ Sev p U U' Q j₀ i, w.length = dd p U U' Q i := by
  intro w hw
  unfold Sev at hw
  unfold dd
  split_ifs at hw ⊢
  · exact length_of_mem_spoil hw
  · exact length_of_mem_spoil hw

lemma weight_even (hp : 3 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U)) (j : ℕ) :
    ((Sev p U U' Q j₀ (2 * j)).card : ℝ) / 2 ^ dd p U U' Q (2 * j) ≤
      ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2) := by
  rw [Sev_even, dd_even]
  set a := (Nat.unpair j).1
  set c := (Nat.unpair j).2
  set n := nq p U U' Q (qq a c)
  have hcard : (SS p U U' Q j₀ j).card ≤ 2 ^ n := by
    unfold SS dS
    refine card_spoil_le (Nat.le_add_right _ _) ?_
    rintro g₁ g₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ hpre
    exact sunit_sep hp hUU' hU' hQ hL0 (one_le_qq a c) (ll a c) h₁ h₂ hpre
  have hcardr : ((SS p U U' Q j₀ j).card : ℝ) ≤ 2 ^ n := by exact_mod_cast hcard
  have hd : dS p U U' Q j = n + ll a c := rfl
  rw [hd]
  calc ((SS p U U' Q j₀ j).card : ℝ) / 2 ^ (n + ll a c) ≤ 2 ^ n / 2 ^ (n + ll a c) := by
        gcongr
    _ = 1 / 2 ^ lam a * (1 / 2 ^ lam c) := by
        rw [ll, pow_add, pow_add]
        field_simp

lemma weight_odd (hp : 3 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q) (k : ℕ) :
    ((Sev p U U' Q j₀ (2 * k + 1)).card : ℝ) / 2 ^ dd p U U' Q (2 * k + 1) ≤
      (1 : ℝ) / 2 ^ (k + 4) := by
  rw [Sev_odd, dd_odd]
  have hcard : (SR p U U' Q j₀ k).card ≤ 2 ^ 0 := by
    unfold SR
    refine card_spoil_le (by omega) ?_
    intro g₁ g₂ h₁ h₂ _
    exact rat_sep hp hUU' hU' hQ h₁ h₂ _
  have hcardr : ((SR p U U' Q j₀ k).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  gcongr

/-! ### Assembly -/

lemma pow_ll_le (p a c : ℕ) :
    ((2 : ℝ) ^ p) ^ ll a c ≤ 64 ^ p * ((a + c + 2 : ℝ)) ^ (4 * p) := by
  have hN : (2 ^ p) ^ ll a c ≤ 64 ^ p * (a + c + 2) ^ (4 * p) := by
    have h1 : (2 ^ p) ^ ll a c = (2 ^ lam a * 2 ^ lam c) ^ p := by
      rw [ll, ← pow_mul, ← pow_add, ← pow_mul, mul_comm]
    have h2 : 2 ^ lam a * 2 ^ lam c ≤ 64 * (a + c + 2) ^ 4 := by
      have ha := lam_upper a
      have hc := lam_upper c
      have hac : (a + 2) * (c + 2) ≤ (a + c + 2) ^ 2 := by nlinarith
      calc 2 ^ lam a * 2 ^ lam c ≤ 8 * (a + 2) ^ 2 * (8 * (c + 2) ^ 2) :=
            Nat.mul_le_mul ha hc
        _ = 64 * ((a + 2) * (c + 2)) ^ 2 := by ring
        _ ≤ 64 * ((a + c + 2) ^ 2) ^ 2 := by gcongr
        _ = 64 * (a + c + 2) ^ 4 := by ring
    rw [h1, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left h2 p
  exact_mod_cast hN

/-- **A `{2,3}`-grid lower bound in the block tree.**  Under a one-cylinder length condition,
some path `f` gives an irrational `x f = (j₀ + val f) / Q` with
`|x f - P / (2^a 3^c)| ≥ (1 / (8 · 64^p)) / (2^a 3^c (a + c + 2)^(4p))` for all `a, c, P`. -/
theorem exists_sunit_grid_lower {p U U' Q j₀ : ℕ} (hp : 3 ≤ p) (hUU' : U < U')
    (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U)) :
    ∃ f : ℕ → Bool, Irrational (((j₀ : ℝ) + BlockTreeGeometry.val p U U' f) / Q) ∧
      ∀ a c : ℕ, ∀ P : ℤ,
        (1 / (8 * 64 ^ p) : ℝ) / ((2 ^ a * 3 ^ c : ℝ) * ((a + c + 2 : ℝ)) ^ (4 * p)) ≤
          |((j₀ : ℝ) + BlockTreeGeometry.val p U U' f) / Q - P / (2 ^ a * 3 ^ c)| := by
  have hsum : ∀ I, ∑ i ∈ range I, ((Sev p U U' Q j₀ i).card : ℝ) / 2 ^ dd p U U' Q i < 1 := by
    intro I
    set w : ℕ → ℝ := fun i => ((Sev p U U' Q j₀ i).card : ℝ) / 2 ^ dd p U U' Q i with hw
    have hw0 : ∀ i, 0 ≤ w i := fun i => by positivity
    calc ∑ i ∈ range I, w i ≤ ∑ i ∈ range (2 * I), w i :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hw0 i)
      _ = ∑ j ∈ range I, (w (2 * j) + w (2 * j + 1)) := sum_range_two_mul w I
      _ = ∑ j ∈ range I, w (2 * j) + ∑ j ∈ range I, w (2 * j + 1) := sum_add_distrib
      _ ≤ 1 / 4 + 1 / 8 := by
          gcongr
          · calc ∑ j ∈ range I, w (2 * j) ≤ ∑ j ∈ range I,
                  ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2) :=
                  sum_le_sum fun j _ => weight_even hp hUU' hU' hQ hL0 j
              _ ≤ 1 / 4 := sum_unpair_le I
          · calc ∑ j ∈ range I, w (2 * j + 1) ≤ ∑ k ∈ range I, (1 : ℝ) / 2 ^ (k + 4) :=
                  sum_le_sum fun k _ => weight_odd hp hUU' hU' hQ k
              _ ≤ 1 / 8 - 1 / 2 ^ (I + 3) := sum_geom_le I
              _ ≤ 1 / 8 := by
                  have : (0 : ℝ) ≤ 1 / 2 ^ (I + 3) := by positivity
                  linarith
      _ < 1 := by norm_num
  obtain ⟨f, hf⟩ := exists_path_avoiding (dd p U U' Q) (Sev p U U' Q j₀) length_Sev hsum
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨k, hk⟩ : ∃ k, Denumerable.ofNat ℚ k = ρ :=
      ⟨Denumerable.eqv ℚ ρ, (Denumerable.eqv ℚ).symm_apply_apply ρ⟩
    have h := hf (2 * k + 1)
    rw [dd_odd, Sev_odd] at h
    apply h
    unfold SR
    apply pre_mem_spoil
    rw [hk]
    exact hρ.symm
  · intro a c P
    by_contra hlt
    push Not at hlt
    have h := hf (2 * Nat.pair a c)
    rw [dd_even, Sev_even] at h
    apply h
    unfold SS
    apply pre_mem_spoil
    refine ⟨P, ?_⟩
    simp only [Nat.unpair_pair]
    refine lt_of_lt_of_le hlt ?_
    have hq := one_le_qq a c
    have hbl := pow_ll_le p a c
    unfold rr
    unfold qq at hq ⊢
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    have hq0 : (0 : ℝ) < 2 ^ a * 3 ^ c := by positivity
    calc 8 * (2 ^ a * 3 ^ c) * ((2 : ℝ) ^ p) ^ ll a c
        ≤ 8 * (2 ^ a * 3 ^ c) * (64 ^ p * ((a + c + 2 : ℝ)) ^ (4 * p)) := by gcongr
      _ = 8 * 64 ^ p * (2 ^ a * 3 ^ c * ((a + c + 2 : ℝ)) ^ (4 * p)) := by ring

end NormalNumbers.SqrtTwoRoutes.SUnitTree
