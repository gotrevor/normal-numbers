/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicSteps

/-!
# `Cubic7`: the capped per-pair count and the inflection-event mass (lane G, lap 42)

**Why a cap.**  `cubic_rootSet_le` charges `3^ω` to the inner roots and `3^{9+2l}` to a level
class.  Against the prefix filter (joint step `65/189`, value step `5/9`, steps only below `n`)
these majorants are not summable uniformly in `n`: at `ω = n + 1` the value height is capped at
`n + 1`, only `O(1)` value steps remain, and the inner term is `≈ 3^{n}(65/189)^{n} =
(195/189)^n`; the level terms at `l ≈ n/2` behave the same way.  The true counts carry caps:
`3^{n − max(n+1−ω, l₀)}` for the inner set (`card_innerSet_le`) and `3^{n−(l+1)}` for a level
class (`card_levelSet_le_pow`).  With the caps the inner term is `≤ 3^{n − ω/2}(65/189)^ω
(5/9)^{n−ω}` near the top, exponentially small.

* `cubic_class_le_cap`, `cubic_rootSet_le_cap`: the per-pair count with both caps.
* `InflStep`, `inflρ`, `inflStep_weight_le`: the inflection step at heights `(P, a, b)` and shift
  `M` (joint `65/189` while `k + 4 ≤ a`, then value `5/9` while `k + 2 ≤ b`).
* `cubic7_inflEv_mass_le`: the weight of `Cubic7 ∧ InflEv P a b` is `≤ ∏_{2 ≤ k < n} inflρ`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The capped per-pair count -/

open Classical in
/-- The per-level term of `cubic_rootSet_le`. -/
noncomputable def cubicLevelTerm (n l : ℕ) (G : ℤ[X]) : ℝ :=
  (3 : ℝ) ^ (9 + 2 * l) *
      (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
    ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
      (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧ CritEvP (8 + 2 * l) K G
        then 1 else 0)

theorem cubicLevelTerm_nonneg (n l : ℕ) (G : ℤ[X]) : 0 ≤ cubicLevelTerm n l G := by
  unfold cubicLevelTerm
  refine add_nonneg (by split_ifs <;> positivity) (sum_nonneg fun K _ => ?_)
  split_ifs <;> positivity

open Classical in
/-- **Per class, capped**: the bound of `cubic_class_le`, and at most `3^{n−(l+1)}` on the
inflection event at heights `(6+2l, 6+3l)`. -/
theorem cubic_class_le_cap {G : ℤ[X]} (hG : CubicShape G) {n : ℕ} {t u : ℤ} {H : ℤ[X]}
    (hu3 : ¬ (3 : ℤ) ∣ u) (hQ : (3 : ℤ) ^ (2 * n + 10) ∣ (hasseDeriv 2 G).eval t)
    (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hF : InflForm G (G.eval t) (G.derivative.eval t) ((hasseDeriv 2 G).eval t) u t H)
    {ω l : ℕ} (hωn : ω ≤ n + 1) (hWω : (3 : ℤ) ^ ω ∣ G.derivative.eval t)
    (hWex : ω < n + 1 → ¬ (3 : ℤ) ^ (ω + 1) ∣ G.derivative.eval t) (hl : 6 + 2 * l ≤ ω)
    {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) :
    ((levelSet G t n (n + 1) l c).card : ℝ) ≤ min (cubicLevelTerm n l G)
      ((3 : ℝ) ^ (n - (l + 1)) *
        (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0)) := by
  refine le_min ?_ ?_
  · unfold cubicLevelTerm
    exact cubic_class_le hG hu3 hQ hu hF hωn hWω hWex hl hc
  rcases (levelSet G t n (n + 1) l c).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · rw [he, card_empty, Nat.cast_zero]
    split_ifs <;> positivity
  have hQ8 : (3 : ℤ) ^ (n + 1 + 8) ∣ (hasseDeriv 2 G).eval t :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hQ
  have hW62 : (3 : ℤ) ^ (6 + 2 * l) ∣ G.derivative.eval t := dvd_trans (pow_dvd_pow 3 hl) hWω
  have hIE : InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G :=
    ⟨t, hQ, hW62, levelSet_gate hF hW62 hQ8 hs⟩
  rw [if_pos hIE, mul_one]
  exact_mod_cast card_levelSet_le_pow _ _ _ _ _ _

open Classical in
/-- **The per-pair count of the cubic stratum, capped.**  As `cubic_rootSet_le`, with the inner
term capped at `3^{n − ⌊(ω−4)/2⌋}` and each level term capped at `3^{n−(l+1)}` on its inflection
event.  The caps are what make the count summable against the prefix filter uniformly in `n`. -/
@[blueprint (title := "Cubic stratum: per-polynomial root count with the inner and level caps")]
theorem cubic_rootSet_le_cap {G : ℤ[X]} (hG : CubicShape G) (n : ℕ) :
    ((rootSet G n (n + 1)).card : ℝ) ≤
      ∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) +
      ∑ l ∈ range (n + 1), 2 * min (cubicLevelTerm n l G)
        ((3 : ℝ) ^ (n - (l + 1)) *
          (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0)) := by
  obtain ⟨t, u, H, hu3, hQ, hu, hF⟩ := cubicShape_inflForm hG (2 * n + 10)
  obtain ⟨ω, hωn, hWω, hWex⟩ : ∃ ω, ω ≤ n + 1 ∧ (3 : ℤ) ^ ω ∣ G.derivative.eval t ∧
      (ω < n + 1 → ¬ (3 : ℤ) ^ (ω + 1) ∣ G.derivative.eval t) := by
    by_cases hWN : (3 : ℤ) ^ (n + 1) ∣ G.derivative.eval t
    · exact ⟨n + 1, le_rfl, hWN, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨K', hK', h1, h2⟩ := exists_exact_val _ n hWN
      exact ⟨K', by omega, h1, fun _ => h2⟩
  have hQ8 : (3 : ℤ) ^ (n + 1 + 8) ∣ (hasseDeriv 2 G).eval t :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hQ
  set l₀ := (ω - 4) / 2 with hl₀
  have hcov := card_rootSet_le_cover G t n (n + 1) l₀
  have hcovR : ((rootSet G n (n + 1)).card : ℝ) ≤ ((innerSet G t n (n + 1) l₀).card : ℝ) +
      ∑ l ∈ range l₀, (((levelSet G t n (n + 1) l 1).card : ℝ) +
        ((levelSet G t n (n + 1) l 2).card : ℝ)) := by exact_mod_cast hcov
  -- inner
  have hin := card_innerSet_le hF hωn hWω hWex hQ8 (l₀ := l₀) (by omega) (M := n)
  have hinR : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ ∑ ω ∈ range (n + 2),
      (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) := by
    split_ifs at hin with hV
    · have hIE : InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G := ⟨t, hQ, hWω, hV⟩
      have h1 : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ 3 ^ min ω (n - (ω - 4) / 2) := by
        have : (innerSet G t n (n + 1) l₀).card ≤ 3 ^ min ω (n - (ω - 4) / 2) :=
          hin.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      refine h1.trans ?_
      have := single_le_sum (f := fun ω => (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0))
        (fun ω _ => by split_ifs <;> positivity) (mem_range.2 (show ω < n + 2 by omega))
      simpa [hIE] using this
    · have h0 : (innerSet G t n (n + 1) l₀).card = 0 := by omega
      rw [h0, Nat.cast_zero]
      exact sum_nonneg fun ω _ => by split_ifs <;> positivity
  -- levels
  set T : ℕ → ℝ := fun l => min (cubicLevelTerm n l G)
      ((3 : ℝ) ^ (n - (l + 1)) *
        (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0)) with hT
  have hT0 : ∀ l, 0 ≤ T l := fun l => by
    simp only [hT]
    exact le_min (cubicLevelTerm_nonneg n l G) (by split_ifs <;> positivity)
  have hlev : ∑ l ∈ range l₀, (((levelSet G t n (n + 1) l 1).card : ℝ) +
      ((levelSet G t n (n + 1) l 2).card : ℝ)) ≤ ∑ l ∈ range (n + 1), 2 * T l := by
    calc _ ≤ ∑ l ∈ range l₀, 2 * T l := by
          refine sum_le_sum fun l hl => ?_
          have hl' : 6 + 2 * l ≤ ω := by
            have h1 : l + 1 ≤ (ω - 4) / 2 := by have := mem_range.1 hl; rw [← hl₀]; omega
            have h2 := (Nat.le_div_iff_mul_le (by norm_num)).1 h1
            omega
          have h1 := cubic_class_le_cap hG hu3 hQ hu hF hωn hWω hWex hl' (c := 1) (by norm_num)
          have h2 := cubic_class_le_cap hG hu3 hQ hu hF hωn hWω hWex hl' (c := 2) (by norm_num)
          simp only [hT]; linarith
      _ ≤ ∑ l ∈ range (n + 1), 2 * T l :=
          sum_le_sum_of_subset_of_nonneg (fun x hx => by
            rw [mem_range] at hx ⊢
            have h := Nat.div_le_self (ω - 4) 2
            rw [← hl₀] at h
            omega)
            fun l _ _ => by have := hT0 l; positivity
  calc _ ≤ _ := hcovR
    _ ≤ _ := add_le_add hinR hlev

/-! ### The inflection step and its weight -/

/-- The inflection step at heights `(P, a, b)` and shift `M`: in the window
`M + 2 ≤ k`, `k + 5 ≤ P`, `k + 2 ≤ b`, the value step, and the joint step while `k + 4 ≤ a`. -/
def InflStep (e M P a b k : ℕ) (l l' : List ℕ) : Prop :=
  M + 2 ≤ k → k + 5 ≤ P → k + 2 ≤ b → ValStepI e k l l' ∧ (k + 4 ≤ a → JointStepI e k l l')

/-- The weight of the inflection step. -/
noncomputable def inflρ (M P a b k : ℕ) : ℝ :=
  if M + 2 ≤ k ∧ k + 5 ≤ P ∧ k + 2 ≤ b then (if k + 4 ≤ a then 65 / 189 else 5 / 9) else 1

theorem inflρ_nonneg (M P a b k : ℕ) : 0 ≤ inflρ M P a b k := by
  unfold inflρ; split_ifs <;> norm_num

open Classical in
/-- **The inflection step has fresh-letter weight `≤ inflρ`.** -/
theorem inflStep_weight_le (e M P a b k : ℕ) (l l' : List ℕ) (hl : l.length = k)
    (hl' : l'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if InflStep e M P a b k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ)
      else 0) ≤ inflρ M P a b k := by
  unfold inflρ
  by_cases hw : M + 2 ≤ k ∧ k + 5 ≤ P ∧ k + 2 ≤ b
  · rw [if_pos hw]
    by_cases ha : k + 4 ≤ a
    · rw [if_pos ha]
      exact (tsum_letG_ite_mono fun q hq => (hq hw.1 hw.2.1 hw.2.2).2 ha).trans
        (jointStepI_weight_le e k l l' hl hl')
    · rw [if_neg ha]
      exact (tsum_letG_ite_mono fun q hq => (hq hw.1 hw.2.1 hw.2.2).1).trans
        (valStepI_weight_le e k l l' hl hl')
  · rw [if_neg hw]
    exact tsum_letG_ite_le_one _

/-! ### The mass of the inflection event -/

/-- The `v = 1` Taylor shape of every pair polynomial (shift `0`), for `3 ∣ e`. -/
theorem shapeAt_zero_pairPolyS {e : ℕ} (he : 3 ∣ e) (w w' : List ℕ) :
    ShapeAt 0 (pairPolyS e w w') := fun k => by
  simpa using zoom_coeff_dvd (L := 0) (by simpa using he) [] w w' rfl k

/-- A `Cubic7` pair with an inflection event at heights `(P, a, b)`, `a ≥ 4`, passes the
inflection steps `2 ≤ k < n`. -/
theorem cubic7_prefixEv {e n P a b : ℕ} (he : 3 ∣ e) {W W' : List ℕ} (hW : W.length = n)
    (hW' : W'.length = n) (hc : Cubic7 e W W') (hI : InflEv P a b (pairPolyS e W W'))
    (ha : 4 ≤ a) : PrefixEv (InflStep e 0 P a b) 2 n W W' := by
  obtain ⟨t, hP, haT, hbT⟩ := hI
  intro k hk2 hkn hM hkP hkb
  exact cubic_inflSteps (M := 0) hW hW' (shapeAt_zero_pairPolyS he W W') hc.2.2 hP haT hbT
    (by omega) k (by omega) hkP hkb hkn

open Classical in
/-- **The inflection-event mass of `Cubic7`.**  The weight of pairs in `Cubic7` with an inflection
event at heights `(P, a, b)`, `a ≥ 4`, is at most `∏_{2 ≤ k < n} inflρ 0 P a b k`: the joint
weight `65/189` for `2 ≤ k ≤ a − 4` and the value weight `5/9` up to `k ≤ b − 2` (steps
`k < n`, `k ≤ P − 5`). -/
@[blueprint (title := "Cubic7 inflection-event mass: joint 65/189 steps up to a - 4, then value 5/9 steps up to b - 2")]
theorem cubic7_inflEv_mass_le (e n P a b : ℕ) (he : 3 ∣ e) (ha : 4 ≤ a) :
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) ∧
          InflEv P a b (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)) then (1 : ℝ) else 0)) ≤
      ∏ k ∈ Ico 2 n, inflρ 0 P a b k := by
  have hmass := prefixMass_le_prod (InflStep e 0 P a b) 2 (inflρ 0 P a b)
    (inflρ_nonneg 0 P a b) (fun k _ l l' hl hl' => inflStep_weight_le e 0 P a b k l l' hl hl')
    n n le_rfl
  refine le_trans ?_ hmass
  unfold prefixMass
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite 1 (by norm_num) _)
    (summable_wt_ite 1 (by norm_num) _)
  have hw := mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2)
  split_ifs with hE hP
  · exact le_rfl
  · exact absurd (cubic7_prefixEv he (by simp) (by simp) hE.1 hE.2 ha) hP
  · simpa using hw
  · exact le_rfl

end NormalNumbers.CollatzMirror.Sibling
