/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GridOccupancy

/-!
# The full uniform family fails the gap threshold at `θ_s = 1/(4^s - 1)`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Let `D = 4^s - 1`, `r = 3s`,
`M = 2^r`, labels `Fv S = Σ_{j ∈ S} 4^j` for `S ⊆ range r`.  Since `4^s ≡ 1 (mod D)`, column
`j % s` is all that matters: `Fv S ≡ g S = Σ_{j ∈ S} 4^(j % s)`.

* `fv_modEq`: `Fv S ≡ g S (mod D)`.
* `good_phase`: if `S = U ∪ V` with `U` avoiding the top column `{s-1, 2s-1, 3s-1}` and `V` one
  or two of its three positions, then `4^(s-1) ≤ g S ≤ 3·4^(s-1) - 1`, so `Fv S / D` is an
  integer plus a phase in `(1/4, 3/4)`.
* `card_good`: these labels number `6 · 2^(3s-3) = 3M/4`; only the top column's Hamming weight is
  used (six of its eight choices), independent of the other columns.
* `cauchy_sub`: if `∫_a^b Y ≥ c ≥ 0` on `[a,b] ⊆ [0,1]`, then `∫₀¹ Y² ≥ c²/(b - a)`.
* **`full_var_ge`**: for `0 < w ≤ 1/4`,
  `∫₀¹ (cnt - Mw)² ≥ (Mw)² (1/4 - w)² / (1/2 + w)`, via `E = [1/4 - w, 3/4]`: every good
  label's whole window lies in `E`.
* **`full_threshold_fails`**: at `w = 2^-s`, `s ≥ 5`, the pair statistic satisfies
  `V θ_s (3s) w > w (M w)²`.  The identity `(1/4 - w)² - w (1/2 + w) = 1/16 - w` makes the
  LOWER BOUND beat the threshold exactly when `w < 1/16`; at `s = 4` only the bound equals the
  threshold, and the actual variance exceeds it (exact ratios at `s = 1..4`:
  `1/4, 103/160, 2111/768, 264691/34816`, not formalized).
* `g_digSet`, `grid_in_support`, `support_in_grid`: the label `digSet s A` (position `j + h s`
  iff `h < (A / 4^j) % 4`) has `g = A`, so each grid phase `A/D` is a label phase; conversely
  reducing `Fv S` mod `D` puts every label phase on the grid.  Same support.
* **`same_support_separation`** (`s ≥ 5`): the full family's phases are exactly the `D`-grid,
  its pair statistic fails the gap threshold, the legal subfamily `{digSet s A : A < D}` on the
  same phases with unit weights has variance exactly `w (1 - w)` and passes its certificate, and
  the full family covers every closed arc of length `2w`.

**POSITIVE (kernel), exact, about one base per scale.**  `θ_s` varies with `s`; this is not a
statement about any fixed base, and in particular not about `1/√2`.  Together with
`GridOccupancy.dyadic_cert` (the `D`-grid passes its own threshold) it separates the weightings:
the gap threshold of the full uniform family fails while a legal subfamily on the same support
passes, so only the weights differ.  At `1/√2` the column subfamily has new support as well as
new weights.
-/

namespace NormalNumbers.SqrtTwoRoutes.GridSupportGap
open MeasureTheory Filter Finset MetricFibCover PrimeAvgDecay

/-- Column-reduced label value. -/
def g (s : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, 4 ^ (j % s)

/-- The top column. -/
def top (s : ℕ) : Finset ℕ := {s - 1, 2 * s - 1, 3 * s - 1}

/-- Positions off the top column. -/
def rest (s : ℕ) : Finset ℕ := range (3 * s) \ top s

/-- Top-column choices of weight one or two. -/
def mid (s : ℕ) : Finset (Finset ℕ) := (top s).powersetCard 1 ∪ (top s).powersetCard 2

/-- The `3M/4` good labels. -/
def good (s : ℕ) : Finset (Finset ℕ) :=
  ((rest s).powerset ×ˢ mid s).image (fun p => p.1 ∪ p.2)

theorem fv_modEq (s : ℕ) (S : Finset ℕ) : Fv S ≡ g s S [MOD 4 ^ s - 1] := by
  unfold Fv g
  refine Nat.ModEq.sum (fun j _ => ?_)
  have h1 : 4 ^ s ≡ 1 [MOD 4 ^ s - 1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by norm_num))
  have e : 4 ^ j = (4 ^ s) ^ (j / s) * 4 ^ (j % s) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  have := (h1.pow (j / s)).mul_right (4 ^ (j % s))
  simpa using this

theorem top_mod (s : ℕ) (hs : 1 ≤ s) : ∀ j ∈ top s, j % s = s - 1 := by
  intro j hj
  simp only [top, Finset.mem_insert, Finset.mem_singleton] at hj
  have hlt : s - 1 < s := by omega
  rcases hj with h | h | h
  · rw [h, Nat.mod_eq_of_lt hlt]
  · rw [h, show 2 * s - 1 = s - 1 + s * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
  · rw [h, show 3 * s - 1 = s - 1 + s * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]

theorem card_top (s : ℕ) (hs : 1 ≤ s) : (top s).card = 3 := by
  unfold top
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_singleton]

theorem top_sub (s : ℕ) (hs : 1 ≤ s) : top s ⊆ range (3 * s) := by
  intro j hj
  simp only [top, Finset.mem_insert, Finset.mem_singleton] at hj
  rw [Finset.mem_range]; omega

theorem g_top (s : ℕ) (hs : 1 ≤ s) {V : Finset ℕ} (hV : V ⊆ top s) :
    g s V = V.card * 4 ^ (s - 1) := by
  unfold g
  rw [Finset.sum_congr rfl (fun j hj => by rw [top_mod s hs j (hV hj)]), Finset.sum_const,
    smul_eq_mul]

theorem geom4 (s : ℕ) : 3 * (∑ i ∈ range s, 4 ^ i) + 1 = 4 ^ s := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem g_range (s : ℕ) : g s (range (3 * s)) + 1 = 4 ^ s := by
  unfold g
  rw [show 3 * s = s + (s + s) by ring, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∀ x ∈ range s, 4 ^ (x % s) = 4 ^ x := fun x hx => by
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
  have h1 : ∀ x ∈ range s, 4 ^ ((s + x) % s) = 4 ^ x := fun x hx => by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
  have h2 : ∀ x ∈ range s, 4 ^ ((s + (s + x)) % s) = 4 ^ x := fun x hx => by
    rw [Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
  rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have := geom4 s
  have e : (range s).sum (HPow.hPow 4) = ∑ i ∈ range s, 4 ^ i := rfl
  simp only [e] at *
  omega

theorem g_union {s : ℕ} {U V : Finset ℕ} (h : Disjoint U V) : g s (U ∪ V) = g s U + g s V := by
  unfold g; exact Finset.sum_union h

theorem g_rest (s : ℕ) (hs : 1 ≤ s) : g s (rest s) + 1 = 4 ^ (s - 1) := by
  have hd : Disjoint (rest s) (top s) := Finset.sdiff_disjoint
  have hu : rest s ∪ top s = range (3 * s) := Finset.sdiff_union_of_subset (top_sub s hs)
  have h1 := g_range s
  rw [← hu, g_union hd, g_top s hs le_rfl, card_top s hs] at h1
  have h4 : 4 ^ s = 4 * 4 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem mid_sub {s : ℕ} {V : Finset ℕ} (hV : V ∈ mid s) :
    V ⊆ top s ∧ (V.card = 1 ∨ V.card = 2) := by
  unfold mid at hV
  rcases Finset.mem_union.1 hV with h | h
  · exact ⟨(Finset.mem_powersetCard.1 h).1, Or.inl (Finset.mem_powersetCard.1 h).2⟩
  · exact ⟨(Finset.mem_powersetCard.1 h).1, Or.inr (Finset.mem_powersetCard.1 h).2⟩

theorem disj_rest_top (s : ℕ) {U V : Finset ℕ} (hU : U ⊆ rest s) (hV : V ⊆ top s) :
    Disjoint U V :=
  Finset.disjoint_of_subset_left hU (Finset.disjoint_of_subset_right hV Finset.sdiff_disjoint)

/-- Good labels have column value between `4^(s-1)` and `3·4^(s-1) - 1`. -/
theorem good_g (s : ℕ) (hs : 1 ≤ s) {S : Finset ℕ} (hS : S ∈ good s) :
    4 ^ (s - 1) ≤ g s S ∧ g s S + 1 ≤ 3 * 4 ^ (s - 1) := by
  obtain ⟨⟨U, V⟩, hp, rfl⟩ := Finset.mem_image.1 hS
  obtain ⟨hU, hV⟩ := Finset.mem_product.1 hp
  dsimp only at hU hV ⊢
  have hU' := Finset.mem_powerset.1 hU
  obtain ⟨hVt, hVc⟩ := mid_sub hV
  rw [g_union (disj_rest_top s hU' hVt), g_top s hs hVt]
  have hle : g s U ≤ g s (rest s) := Finset.sum_le_sum_of_subset hU'
  have := g_rest s hs
  rcases hVc with h | h <;> rw [h] <;> omega

theorem good_sub (s : ℕ) (hs : 1 ≤ s) : good s ⊆ (range (3 * s)).powerset := by
  intro S hS
  obtain ⟨⟨U, V⟩, hp, rfl⟩ := Finset.mem_image.1 hS
  obtain ⟨hU, hV⟩ := Finset.mem_product.1 hp
  rw [Finset.mem_powerset]
  exact Finset.union_subset ((Finset.mem_powerset.1 hU).trans Finset.sdiff_subset)
    ((mid_sub hV).1.trans (top_sub s hs))

theorem card_mid (s : ℕ) (hs : 1 ≤ s) : (mid s).card = 6 := by
  unfold mid
  rw [Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard,
    card_top s hs]
  · rfl
  · rw [Finset.disjoint_left]
    intro V h1 h2
    have := (Finset.mem_powersetCard.1 h1).2
    have := (Finset.mem_powersetCard.1 h2).2
    omega

/-- **The good count** `6 · 2^(3s-3)`, i.e. `8 · #good = 6 · 2^(3s)`. -/
theorem card_good (s : ℕ) (hs : 1 ≤ s) : 8 * (good s).card = 6 * 2 ^ (3 * s) := by
  have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)
      ↑((rest s).powerset ×ˢ mid s) := by
    rintro ⟨U, V⟩ hp ⟨U', V'⟩ hp' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset] at hp hp'
    have hd := disj_rest_top s hp.1 (mid_sub hp.2).1
    have hd' := disj_rest_top s hp'.1 (mid_sub hp'.2).1
    have hT : Disjoint (rest s) (top s) := Finset.sdiff_disjoint
    simp only at he
    have eU : U = U' := by
      have h1 : (U ∪ V) ∩ rest s = U := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.1,
          Finset.disjoint_iff_inter_eq_empty.1
            (Finset.disjoint_of_subset_left (mid_sub hp.2).1 hT.symm), Finset.union_empty]
      have h2 : (U' ∪ V') ∩ rest s = U' := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp'.1,
          Finset.disjoint_iff_inter_eq_empty.1
            (Finset.disjoint_of_subset_left (mid_sub hp'.2).1 hT.symm), Finset.union_empty]
      rw [← h1, ← h2, he]
    have eV : V = V' := by
      have h1 : (U ∪ V) ∩ top s = V := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (mid_sub hp.2).1,
          Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hp.1 hT),
          Finset.empty_union]
      have h2 : (U' ∪ V') ∩ top s = V' := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (mid_sub hp'.2).1,
          Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hp'.1 hT),
          Finset.empty_union]
      rw [← h1, ← h2, he]
    rw [eU, eV]
  unfold good
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powerset, card_mid s hs]
  have hr : (rest s).card = 3 * s - 3 := by
    unfold rest
    rw [Finset.card_sdiff_of_subset (top_sub s hs), Finset.card_range, card_top s hs]
  rw [hr, show 3 * s = 3 * s - 3 + 3 by omega, pow_add]
  have : 3 * s - 3 + 3 - 3 = 3 * s - 3 := by omega
  rw [this]; ring

/-- Good labels sit at an integer plus a phase in `(1/4, 3/4)`. -/
theorem good_phase (s : ℕ) (hs : 1 ≤ s) {S : Finset ℕ} (hS : S ∈ good s) :
    ∃ q : ℤ, ∃ y : ℝ, 1/4 < y ∧ y < 3/4 ∧
      (Fv S : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) = y + q := by
  obtain ⟨hl, hu⟩ := good_g s hs hS
  have h4 : 4 ^ s = 4 * 4 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hP : 1 ≤ 4 ^ (s - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hlt : g s S < 4 ^ s - 1 := by omega
  have hmod : Fv S % (4 ^ s - 1) = g s S := by
    rw [fv_modEq s S, Nat.mod_eq_of_lt hlt]
  have hdec := Nat.div_add_mod (Fv S) (4 ^ s - 1)
  rw [hmod] at hdec
  have hDpos : (0 : ℝ) < ((4 ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4 ^ s - 1 by omega)
  refine ⟨(Fv S / (4 ^ s - 1) : ℕ), (g s S : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hDpos]
    have : 4 ^ s - 1 < 4 * g s S := by omega
    have : ((4 ^ s - 1 : ℕ) : ℝ) < 4 * (g s S : ℝ) := by exact_mod_cast this
    linarith
  · rw [div_lt_iff₀ hDpos]
    have : 4 * g s S < 3 * (4 ^ s - 1) := by omega
    have : 4 * (g s S : ℝ) < 3 * ((4 ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · have e : (Fv S : ℝ) = ((4 ^ s - 1 : ℕ) : ℝ) * ((Fv S / (4 ^ s - 1) : ℕ) : ℝ) + g s S := by
      exact_mod_cast hdec.symm
    rw [Int.cast_natCast, e]; field_simp; ring

/-- A window whose whole support `(y - w, y]` lies in `[a, b]` integrates to at least `w`. -/
theorem win_int_ge {w y a b : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) (hay : a ≤ y - w) (hyb : y ≤ b)
    (q : ℤ) : w ≤ ∫ t in a..b, win w ((y + q) - t) := by
  have hnn : ∀ t, 0 ≤ win w ((y + q) - t) := fun t => win_nonneg _ _
  calc w = ∫ t in (y - w)..y, (1 : ℝ) := by simp
    _ = ∫ t in (y - w)..y, win w ((y + q) - t) := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall (fun t ht => ?_)
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [show y + q - t = (y - t) + q by ring, win_add_intCast]
        unfold win
        rw [if_pos]
        rw [Int.fract_eq_self.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        linarith [ht.1]
    _ ≤ ∫ t in a..b, win w ((y + q) - t) :=
        intervalIntegral.integral_mono_interval hay (by linarith) hyb
          (Eventually.of_forall (fun t => hnn t)) (ii_a w _ a b)

/-- **Cauchy on a subinterval.** -/
theorem cauchy_sub {Y : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hY : IntervalIntegrable Y volume a b)
    (hY2 : IntervalIntegrable (fun t => Y t ^ 2) volume 0 1) (hc : 0 ≤ c)
    (hI : c ≤ ∫ t in a..b, Y t) : c^2 / (b - a) ≤ ∫ t in (0:ℝ)..1, Y t ^ 2 := by
  have hba : 0 < b - a := by linarith
  obtain ⟨I, hIdef⟩ : ∃ I, (∫ t in a..b, Y t) = I := ⟨_, rfl⟩
  rw [hIdef] at hI
  have hY2ab : IntervalIntegrable (fun t => Y t ^ 2) volume a b :=
    hY2.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le zero_le_one]
                     exact Set.Icc_subset_Icc ha hb)
  set l := I / (b - a)
  have hexp : (∫ t in a..b, (Y t - l)^2) = (∫ t in a..b, Y t ^ 2) - I^2 / (b - a) := by
    have e : (fun t => (Y t - l)^2) = fun t => (Y t ^ 2 - (2 * l) * Y t) + l^2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add (hY2ab.sub (hY.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hY2ab (hY.const_mul _), intervalIntegral.integral_const_mul,
      hIdef, intervalIntegral.integral_const, smul_eq_mul]
    simp only [l]; field_simp; ring
  have hnn : 0 ≤ ∫ t in a..b, (Y t - l)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg _)
  have hsub : (∫ t in a..b, Y t ^ 2) ≤ ∫ t in (0:ℝ)..1, Y t ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab.le hb
      (Eventually.of_forall (fun t => sq_nonneg (Y t))) hY2
  have hcI : c^2 ≤ I^2 := pow_le_pow_left₀ hc hI 2
  calc c^2 / (b - a) ≤ I^2 / (b - a) := div_le_div_of_nonneg_right hcI hba.le
    _ ≤ ∫ t in a..b, Y t ^ 2 := by linarith
    _ ≤ _ := hsub

theorem cnt_ii (θ : ℝ) (r : ℕ) (w a b : ℝ) : IntervalIntegrable (cnt θ r w) volume a b := by
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (range r).powerset
    (fun S _ => ii_a w ((Fv S : ℝ) * θ) a b)
  unfold cnt; simpa [Finset.sum_fn] using this

/-- **Variance lower bound for the full uniform family at `θ_s`.** -/
theorem full_var_ge (s : ℕ) (hs : 1 ≤ s) {w : ℝ} (h0 : 0 < w) (hw : w ≤ 1/4) :
    ((2 : ℝ)^(3 * s) * w)^2 * (1/4 - w)^2 / (1/2 + w) ≤
      ∫ t in (0:ℝ)..1, (cnt (1 / ((4 ^ s - 1 : ℕ) : ℝ)) (3 * s) w t - 2^(3 * s) * w)^2 := by
  set θ := 1 / ((4 ^ s - 1 : ℕ) : ℝ)
  set M : ℝ := 2^(3 * s)
  have hM : 0 < M := by positivity
  have hgood : (3/4) * M * w ≤ ∫ t in (1/4 - w)..(3/4), cnt θ (3 * s) w t := by
    unfold cnt
    rw [intervalIntegral.integral_finsetSum (fun S _ => ii_a w _ _ _)]
    have hcard : ((good s).card : ℝ) = (3/4) * M := by
      have := card_good s hs
      have : (8 : ℝ) * (good s).card = 6 * 2^(3 * s) := by exact_mod_cast this
      simp only [M]; linarith
    calc (3/4) * M * w = ∑ S ∈ good s, w := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ S ∈ good s, ∫ t in (1/4 - w)..(3/4), win w ((Fv S : ℝ) * θ - t) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          obtain ⟨q, y, hy1, hy2, he⟩ := good_phase s hs hS
          rw [he]
          exact win_int_ge h0 (by linarith) (by linarith) hy2.le q
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (good_sub s hs) (fun S _ _ =>
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => win_nonneg _ _))
  have hY : (∫ t in (1/4 - w)..(3/4), (cnt θ (3 * s) w t - M * w)) ≥ M * w * (1/4 - w) := by
    rw [intervalIntegral.integral_sub (cnt_ii _ _ _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  have hc : 0 ≤ M * w * (1/4 - w) := by
    have : 0 ≤ 1/4 - w := by linarith
    positivity
  have := cauchy_sub (Y := fun t => cnt θ (3 * s) w t - M * w) (a := 1/4 - w) (b := 3/4)
    (by linarith) (by linarith) (by norm_num) ((cnt_ii _ _ _ _ _).sub intervalIntegrable_const)
    (dev_ii θ (3 * s) w 0 1) hc hY
  calc (M * w)^2 * (1/4 - w)^2 / (1/2 + w) = (M * w * (1/4 - w))^2 / (3/4 - (1/4 - w)) := by
        congr 1 <;> ring
    _ ≤ _ := this

/-- **The full family fails the gap threshold** at `θ_s`, `w = 2^-s`, `s ≥ 5`. -/
theorem full_threshold_fails (s : ℕ) (hs : 5 ≤ s) :
    (1 / 2 ^ s : ℝ) * (2^(3 * s) * (1 / 2 ^ s))^2 <
      V (1 / ((4 ^ s - 1 : ℕ) : ℝ)) (3 * s) (1 / 2 ^ s) := by
  have h32 : (32 : ℝ) ≤ 2 ^ s := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  set w : ℝ := 1 / 2 ^ s with hwdef
  have h0 : 0 < w := by positivity
  have hw : w ≤ 1/32 := by
    rw [hwdef]; exact one_div_le_one_div_of_le (by norm_num) h32 |>.trans_eq (by norm_num)
  have hge := full_var_ge s (by omega) h0 (by linarith)
  rw [var_eq h0.le (by linarith)] at hge
  refine lt_of_lt_of_le ?_ hge
  set A : ℝ := 2^(3 * s) * w
  have hA : 0 < A := by positivity
  rw [lt_div_iff₀ (by linarith)]
  have key : w * (1/2 + w) < (1/4 - w)^2 := by nlinarith
  have hA2 : 0 < A^2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left key hA2]

/-! ### Same support: every residue is a column value -/

/-- Base-4 digit `i` of `A`. -/
def dig (A i : ℕ) : ℕ := A / 4 ^ i % 4

theorem digit_expand (A s : ℕ) :
    A = ∑ i ∈ range s, dig A i * 4 ^ i + 4 ^ s * (A / 4 ^ s) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := Nat.div_add_mod (A / 4 ^ n) 4
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h1
    unfold dig at ih ⊢
    rw [pow_succ] at h1 ⊢
    have h2 : 4 ^ n * (4 * (A / (4 ^ n * 4)) + A / 4 ^ n % 4) = 4 ^ n * (A / 4 ^ n) := by
      rw [h1]
    nlinarith [ih, h2]

/-- The digit set: column `i` takes its first `dig A i` positions `i, i + s, i + 2s`. -/
def digSet (s A : ℕ) : Finset ℕ := (range (3 * s)).filter (fun j => j / s < dig A (j % s))

theorem col_sum (d x : ℕ) (hd : d < 4) :
    (if 0 < d then 4 ^ x else 0) + ((if 1 < d then 4 ^ x else 0) + (if 2 < d then 4 ^ x else 0)) =
      d * 4 ^ x := by
  interval_cases d <;> simp <;> ring

theorem g_digSet (s A : ℕ) (hA : A < 4 ^ s) : g s (digSet s A) = A := by
  rcases Nat.eq_zero_or_pos s with h | hs
  · subst h
    simp only [pow_zero, Nat.lt_one_iff] at hA
    subst hA
    simp [g, digSet]
  unfold g digSet
  rw [Finset.sum_filter, show 3 * s = s + (s + s) by ring, Finset.sum_range_add,
    Finset.sum_range_add]
  have e0 : ∀ x ∈ range s, (if x / s < dig A (x % s) then 4 ^ (x % s) else 0) =
      if 0 < dig A x then 4 ^ x else 0 := fun x hx => by
    have hx := Finset.mem_range.1 hx
    rw [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
  have e1 : ∀ x ∈ range s, (if (s + x) / s < dig A ((s + x) % s) then 4 ^ ((s + x) % s) else 0) =
      if 1 < dig A x then 4 ^ x else 0 := fun x hx => by
    have hx := Finset.mem_range.1 hx
    rw [show s + x = x + s * 1 by ring, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hx,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have e2 : ∀ x ∈ range s, (if (s + (s + x)) / s < dig A ((s + (s + x)) % s)
      then 4 ^ ((s + (s + x)) % s) else 0) = if 2 < dig A x then 4 ^ x else 0 := fun x hx => by
    have hx := Finset.mem_range.1 hx
    rw [show s + (s + x) = x + s * 2 by ring, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hx,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun x _ => col_sum (dig A x) x (Nat.mod_lt _ (by norm_num)))]
  have := digit_expand A s
  rw [Nat.div_eq_of_lt hA, mul_zero, add_zero] at this
  exact this.symm

theorem digSet_sub (s A : ℕ) : digSet s A ⊆ range (3 * s) := Finset.filter_subset _ _

/-- **Forward containment**: every grid phase `A/D` is a label phase of the full family. -/
theorem grid_in_support (s : ℕ) {A : ℕ} (hA : A < 4 ^ s - 1) :
    ∃ q : ℤ, (Fv (digSet s A) : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) =
      (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + q := by
  have hmod : Fv (digSet s A) % (4 ^ s - 1) = A := by
    rw [fv_modEq s _, g_digSet s A (by omega), Nat.mod_eq_of_lt hA]
  have hdec := Nat.div_add_mod (Fv (digSet s A)) (4 ^ s - 1)
  rw [hmod] at hdec
  have hDpos : (0 : ℝ) < ((4 ^ s - 1 : ℕ) : ℝ) := by
    have : 0 < 4 ^ s - 1 := by omega
    exact_mod_cast this
  refine ⟨(Fv (digSet s A) / (4 ^ s - 1) : ℕ), ?_⟩
  have e : (Fv (digSet s A) : ℝ) =
      ((4 ^ s - 1 : ℕ) : ℝ) * ((Fv (digSet s A) / (4 ^ s - 1) : ℕ) : ℝ) + A := by
    exact_mod_cast hdec.symm
  rw [Int.cast_natCast, e]; field_simp; ring

/-- **Reverse containment**: every label phase of the full family is a grid phase. -/
theorem support_in_grid (s : ℕ) (hs : 1 ≤ s) (S : Finset ℕ) :
    ∃ A : ℕ, A < 4 ^ s - 1 ∧ ∃ q : ℤ, (Fv S : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) =
      (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + q := by
  have hD : 0 < 4 ^ s - 1 := by
    have : 4 ≤ 4 ^ s := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have hDpos : (0 : ℝ) < ((4 ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast hD
  refine ⟨Fv S % (4 ^ s - 1), Nat.mod_lt _ hD, (Fv S / (4 ^ s - 1) : ℕ), ?_⟩
  have e : (Fv S : ℝ) = ((4 ^ s - 1 : ℕ) : ℝ) * ((Fv S / (4 ^ s - 1) : ℕ) : ℝ) +
      ((Fv S % (4 ^ s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (Fv S) (4 ^ s - 1)).symm
  rw [Int.cast_natCast, e]; field_simp; ring

/-- Weighted count of the legal subfamily `{digSet s A : A < D}` at `θ_s`. -/
noncomputable def subcnt (s : ℕ) (w t : ℝ) : ℝ :=
  WeightedGap.wcnt (range (4 ^ s - 1)) (fun _ => 1)
    (fun A : ℕ => (Fv (digSet s A) : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ))) w t

theorem subcnt_eq (s : ℕ) (w t : ℝ) :
    subcnt s w t = GridOccupancy.gcnt (4 ^ s - 1) w t := by
  unfold subcnt GridOccupancy.gcnt WeightedGap.wcnt
  refine Finset.sum_congr rfl (fun A hA => ?_)
  obtain ⟨q, hq⟩ := grid_in_support s (Finset.mem_range.1 hA)
  dsimp only
  rw [hq, show (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + q - t = ((A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) - t) + q
    by ring, win_add_intCast]

/-- **Same-support separation at the moving base `θ_s = 1/(4^s - 1)`**, `w = 2^-s`, `s ≥ 5`.
(1) The full family's phases are exactly the `D`-grid (both containments).  (2) Its pair statistic
fails the gap threshold.  (3) The legal subfamily `{digSet s A : A < D}`, on the same phases with
unit weights, has variance exactly `w (1 - w)` and passes its weighted certificate.  (4) Hence the
full family covers every closed arc of length `2w`. -/
theorem same_support_separation (s : ℕ) (hs : 5 ≤ s) :
    (∀ S : Finset ℕ, ∃ A : ℕ, A < 4 ^ s - 1 ∧ ∃ q : ℤ, (Fv S : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) =
        (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + q) ∧
    (∀ A < 4 ^ s - 1, digSet s A ⊆ range (3 * s) ∧ ∃ q : ℤ,
        (Fv (digSet s A) : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) =
          (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + q) ∧
    (1 / 2 ^ s : ℝ) * (2^(3 * s) * (1 / 2 ^ s))^2 <
      V (1 / ((4 ^ s - 1 : ℕ) : ℝ)) (3 * s) (1 / 2 ^ s) ∧
    (∫ t in (0:ℝ)..1, (subcnt s (1 / 2 ^ s) t - ((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2) =
      (1 / 2 ^ s) * (1 - 1 / 2 ^ s) ∧
    (∫ t in (0:ℝ)..1, (subcnt s (1 / 2 ^ s) t - ((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2) <
      (1 / 2 ^ s) * (((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2 ∧
    (∀ z : ℝ, ∃ S ∈ (range (3 * s)).powerset, ∃ k : ℤ,
      z ≤ (Fv S : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) + k ∧
        (Fv S : ℝ) * (1 / ((4 ^ s - 1 : ℕ) : ℝ)) + k ≤ z + 2 * (1 / 2 ^ s)) := by
  have hs1 : 1 ≤ s := by omega
  have hfun : subcnt s (1 / 2 ^ s) = GridOccupancy.gcnt (4 ^ s - 1) (1 / 2 ^ s) :=
    funext (subcnt_eq s _)
  refine ⟨support_in_grid s hs1, fun A hA => ⟨digSet_sub s A, grid_in_support s hA⟩,
    full_threshold_fails s hs, ?_, ?_, fun z => ?_⟩
  · rw [hfun]; exact GridOccupancy.dyadic_var s hs1
  · rw [hfun]; exact GridOccupancy.dyadic_cert s hs1
  · obtain ⟨A, hA, k, hk1, hk2⟩ := GridOccupancy.dyadic_cover s hs1 z
    obtain ⟨q, hq⟩ := grid_in_support s (Finset.mem_range.1 hA)
    refine ⟨digSet s A, Finset.mem_powerset.2 (digSet_sub s A), k - q, ?_, ?_⟩ <;>
      push_cast <;> rw [hq] <;> linarith

end NormalNumbers.SqrtTwoRoutes.GridSupportGap
