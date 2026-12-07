/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DiskMean

/-!
# Taylor shape on the parameter disk; the low strata of the degenerate gaps (lane G, lap 30)

Write the disk parameter as `r = 2 + 9s` and view every collision polynomial as a polynomial in
`s`.  `DiskTaylor α β F` says `F = c + 3^α d·s + 3^β s² G(s)` with integer `c, d` and `G ∈ ℤ[X]`:
the linear coefficient is divisible by `3^α`, every higher coefficient by `3^β`.  The class is
closed under sums, and under products when `β ≤ 2α`, so it is computed letter by letter.

**What is proved.**
* `card_roots_le_of_taylor` (the Hensel count in Taylor form): if `F = c + 3^t u s + 3^{t+1} s² G`
  with `3 ∤ u`, then among `s < 3^M` at most `3^{M+t−L}` are roots of `F` mod `3^L`, and none
  unless `3^t ∣ c`.  It needs no derivative at a point: the linear coefficient dominates.
* `diskTaylor_wordPolyS`: every word polynomial `wordVal (2 + 9s) w` has shape `(3, 5)`.
* `diskTaylor_pairPolyS`: for `3 ∣ e` the pair polynomial `wordVal(2+9s) w − (2+9s)^{2e} wordVal(2+9s) w'`
  has shape `(3, 5)`.  The point is the quadratic coefficient of `(2+9s)^6`: `81·C(6,2)·16` has
  valuation `5`, not `4`.
* `diskCount_le_of_low`: for `3 ∣ e`, a pair whose linear coefficient is not divisible by `3^5`
  (that is `v_3 h'(2) ≤ 2` in the language of lap 29: strata `τ = 1, 2`) collides for at most
  `27` of the `3^n` disk parameters mod `3^{n+1}`, so it contributes at most `81` to the disk mean.
* `diskColl_le_low_add_high`: for `3 ∣ e`, `diskColl e n ≤ 81 + diskCollHigh e n`, where
  `diskCollHigh` keeps only the pairs with `3^5 ∣` linear coefficient (`τ ≥ 3`).
* `degenerateGapBounded_of_high`: the open node `DegenerateGapBounded` follows from
  `HighStratumBounded` (open, below).

So the degenerate gaps are reduced to their high stratum `τ ≥ 3`, which the lap-29 probe measured
at frequency `≈ 0.037` and under `3%` of the disk mass (`e = 3`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The Taylor shape -/

/-- `F = c + 3^α d X + 3^β X² G`: linear coefficient divisible by `3^α`, higher coefficients by
`3^β`. -/
def DiskTaylor (α β : ℕ) (F : ℤ[X]) : Prop :=
  ∃ c d : ℤ, ∃ G : ℤ[X], F = C c + C d * 3 ^ α * X + 3 ^ β * (X ^ 2 * G)

theorem diskTaylor_C (α β : ℕ) (c : ℤ) : DiskTaylor α β (C c) :=
  ⟨c, 0, 0, by simp⟩

theorem diskTaylor_one (α β : ℕ) : DiskTaylor α β 1 :=
  ⟨1, 0, 0, by simp⟩

theorem DiskTaylor.add {α β : ℕ} {F F' : ℤ[X]} (h : DiskTaylor α β F) (h' : DiskTaylor α β F') :
    DiskTaylor α β (F + F') := by
  obtain ⟨c, d, G, rfl⟩ := h
  obtain ⟨c', d', G', rfl⟩ := h'
  exact ⟨c + c', d + d', G + G', by simp only [map_add]; ring⟩

theorem DiskTaylor.neg {α β : ℕ} {F : ℤ[X]} (h : DiskTaylor α β F) : DiskTaylor α β (-F) := by
  obtain ⟨c, d, G, rfl⟩ := h
  exact ⟨-c, -d, -G, by simp only [map_neg]; ring⟩

theorem DiskTaylor.sub {α β : ℕ} {F F' : ℤ[X]} (h : DiskTaylor α β F) (h' : DiskTaylor α β F') :
    DiskTaylor α β (F - F') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem DiskTaylor.mono {α β α' β' : ℕ} {F : ℤ[X]} (h : DiskTaylor α β F) (ha : α' ≤ α)
    (hb : β' ≤ β) : DiskTaylor α' β' F := by
  obtain ⟨c, d, G, rfl⟩ := h
  refine ⟨c, d * 3 ^ (α - α'), 3 ^ (β - β') * G, ?_⟩
  have h1 : (3 : ℤ[X]) ^ α = 3 ^ α' * 3 ^ (α - α') := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have h2 : (3 : ℤ[X]) ^ β = 3 ^ β' * 3 ^ (β - β') := by rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [h1, h2]; simp only [map_mul, map_pow]
  have : (C (3 : ℤ)) = 3 := rfl
  rw [this]; ring

theorem DiskTaylor.mul {α β : ℕ} {F F' : ℤ[X]} (h : DiskTaylor α β F) (h' : DiskTaylor α β F')
    (hb : β ≤ 2 * α) : DiskTaylor α β (F * F') := by
  obtain ⟨c, d, G, rfl⟩ := h
  obtain ⟨c', d', G', rfl⟩ := h'
  refine ⟨c * c', c * d' + d * c',
    C d * C d' * 3 ^ (2 * α - β) + C c * G' + C c' * G + 3 ^ α * X * (C d * G' + C d' * G)
      + 3 ^ β * X ^ 2 * (G * G'), ?_⟩
  have h2 : (3 : ℤ[X]) ^ (2 * α) = 3 ^ β * 3 ^ (2 * α - β) := by
    rw [← pow_add, Nat.add_sub_cancel' hb]
  simp only [map_mul, map_add]
  linear_combination (C d * C d' * X ^ 2) * h2

theorem DiskTaylor.three_mul {α β : ℕ} {F : ℤ[X]} (h : DiskTaylor α β F) :
    DiskTaylor (α + 1) (β + 1) (3 * F) := by
  obtain ⟨c, d, G, rfl⟩ := h
  refine ⟨3 * c, d, G, ?_⟩
  simp only [map_mul]
  have : (C (3 : ℤ)) = 3 := rfl
  rw [this]; ring

theorem DiskTaylor.pow {α β : ℕ} {F : ℤ[X]} (h : DiskTaylor α β F) (hb : β ≤ 2 * α) :
    ∀ k : ℕ, DiskTaylor α β (F ^ k)
  | 0 => by rw [pow_zero]; exact diskTaylor_one α β
  | k + 1 => by rw [pow_succ]; exact (h.pow hb k).mul h hb

theorem DiskTaylor.eval {α β : ℕ} {F : ℤ[X]} {c d : ℤ} {G : ℤ[X]}
    (hF : F = C c + C d * 3 ^ α * X + 3 ^ β * (X ^ 2 * G)) (s : ℤ) :
    F.eval s = c + d * 3 ^ α * s + 3 ^ β * (s ^ 2 * G.eval s) := by
  rw [hF]; simp

theorem DiskTaylor.coeff_one {α β : ℕ} {F : ℤ[X]} {c d : ℤ} {G : ℤ[X]}
    (hF : F = C c + C d * 3 ^ α * X + 3 ^ β * (X ^ 2 * G)) : F.coeff 1 = d * 3 ^ α := by
  rw [hF]
  have h3 : ((3 : ℤ[X]) ^ α) = C (3 ^ α) := by simp
  have h3' : ((3 : ℤ[X]) ^ β) = C (3 ^ β) := by simp
  rw [h3, h3', mul_comm (C d) (C _), ← map_mul, coeff_add, coeff_add, coeff_C, coeff_C_mul_X,
    coeff_C_mul, coeff_X_pow_mul']
  simp [mul_comm]

/-! ### The Hensel count in Taylor form -/

/-- Roots of `c + 3^t u s + 3^{t+1} s² G(s)` with `3 ∤ u` are clustered mod `3^{L−t}`. -/
theorem dvd_sub_of_taylor_roots {F : ℤ[X]} {t : ℕ} {c u : ℤ} {G : ℤ[X]}
    (hF : F = C c + C u * 3 ^ t * X + 3 ^ (t + 1) * (X ^ 2 * G)) (hu : ¬ (3 : ℤ) ∣ u) {L : ℕ}
    (hL : t ≤ L) {s s' : ℤ} (hs : (3 : ℤ) ^ L ∣ F.eval s) (hs' : (3 : ℤ) ^ L ∣ F.eval s') :
    (3 : ℤ) ^ (L - t) ∣ s - s' := by
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub s s' (X ^ 2 * G)
  have hdiff : F.eval s - F.eval s' = 3 ^ t * ((s - s') * (u + 3 * q)) := by
    rw [DiskTaylor.eval hF s, DiskTaylor.eval hF s']
    simp only [eval_mul, eval_pow, eval_X] at hq
    rw [pow_succ]
    linear_combination (3 ^ t * 3 : ℤ) * hq
  have hw3 : ¬ (3 : ℤ) ∣ u + 3 * q := by
    intro hd; exact hu ((dvd_add_left (dvd_mul_right 3 q)).1 hd)
  have hL' : (3 : ℤ) ^ L = 3 ^ t * 3 ^ (L - t) := by rw [← pow_add, Nat.add_sub_cancel' hL]
  have hD : (3 : ℤ) ^ t * 3 ^ (L - t) ∣ 3 ^ t * ((s - s') * (u + 3 * q)) := by
    rw [← hL', ← hdiff]; exact dvd_sub hs hs'
  have hD2 : (3 : ℤ) ^ (L - t) ∣ (s - s') * (u + 3 * q) :=
    (mul_dvd_mul_iff_left (by positivity)).1 hD
  have hcop : IsCoprime ((3 : ℤ) ^ (L - t)) (u + 3 * q) :=
    ((Int.prime_three.coprime_iff_not_dvd).2 hw3).pow_left
  exact hcop.dvd_of_dvd_mul_right hD2

/-- A root in Taylor form forces `3^t ∣ c`. -/
theorem dvd_const_of_taylor_root {F : ℤ[X]} {t : ℕ} {c u : ℤ} {G : ℤ[X]}
    (hF : F = C c + C u * 3 ^ t * X + 3 ^ (t + 1) * (X ^ 2 * G)) {L : ℕ} (hL : t ≤ L) {s : ℤ}
    (hs : (3 : ℤ) ^ L ∣ F.eval s) : (3 : ℤ) ^ t ∣ c := by
  rw [DiskTaylor.eval hF s] at hs
  have h1 : (3 : ℤ) ^ t ∣ c + u * 3 ^ t * s + 3 ^ (t + 1) * (s ^ 2 * G.eval s) :=
    dvd_trans (pow_dvd_pow 3 hL) hs
  have h2 : (3 : ℤ) ^ t ∣ u * 3 ^ t * s + 3 ^ (t + 1) * (s ^ 2 * G.eval s) := by
    refine dvd_add ⟨u * s, by ring⟩ ⟨3 * (s ^ 2 * G.eval s), by ring⟩
  have := dvd_sub h1 h2
  simpa [add_assoc] using this

/-- **The Hensel count in Taylor form.**  If `F = c + 3^t u s + 3^{t+1} s² G(s)` with `3 ∤ u`,
then among `s < 3^M` at most `3^{M+t−L}` satisfy `3^L ∣ F(s)`, and none unless `3^t ∣ c`. -/
@[blueprint (title := "Hensel count in Taylor form on the parameter disk: a dominant linear coefficient of valuation t gives at most 3^(M+t-L) roots mod 3^L")]
theorem card_roots_le_of_taylor {F : ℤ[X]} {t : ℕ} {c u : ℤ} {G : ℤ[X]}
    (hF : F = C c + C u * 3 ^ t * X + 3 ^ (t + 1) * (X ^ 2 * G)) (hu : ¬ (3 : ℤ) ∣ u) {L : ℕ}
    (hL : t ≤ L) (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤
      if (3 : ℤ) ^ t ∣ c then 3 ^ (M + t - L) else 0 := by
  split_ifs with h2
  · have := card_le_of_modEq_pow (S := (range (3 ^ M)).filter
        (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))) (M := M) (j := L - t)
        (filter_subset _ _) (by
          intro s hs s' hs'
          have hd := dvd_sub_of_taylor_roots hF hu hL (mem_filter.1 hs).2 (mem_filter.1 hs').2
          have : s' ≡ s [MOD 3 ^ (L - t)] := by
            rw [Nat.modEq_iff_dvd]; push_cast; exact hd
          exact this.symm)
    calc _ ≤ 3 ^ (M - (L - t)) := this
      _ ≤ 3 ^ (M + t - L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro s _ hs
    exact h2 (dvd_const_of_taylor_root hF hL hs)

/-! ### Word polynomials on the disk, in the variable `s` (`r = 2 + 9s`) -/

/-- The word polynomial in the disk variable: `s ↦ wordVal (2 + 9s) w`. -/
noncomputable def wordPolyS (w : List ℕ) : ℤ[X] := wordVal (2 + 9 * X : ℤ[X]) w

theorem eval_wordPolyS (s : ℤ) : ∀ w : List ℕ, (wordPolyS w).eval s = wordVal (2 + 9 * s) w
  | [] => by simp [wordPolyS, wordVal]
  | a :: w => by
      have ih := eval_wordPolyS s w
      simp only [wordPolyS] at ih ⊢
      simp [wordVal, ih]

theorem diskTaylor_base (β : ℕ) : DiskTaylor 2 β (2 + 9 * X) :=
  ⟨2, 1, 0, by simp; norm_num⟩

theorem diskTaylor_base_pow (k : ℕ) : DiskTaylor 2 4 ((2 + 9 * X : ℤ[X]) ^ k) :=
  (diskTaylor_base 4).pow (by norm_num) k

/-- **Every word polynomial has Taylor shape `(3, 5)` on the disk.** -/
theorem diskTaylor_wordPolyS : ∀ w : List ℕ, DiskTaylor 3 5 (wordPolyS w)
  | [] => by simpa [wordPolyS, wordVal] using diskTaylor_one 3 5
  | a :: w => by
      have ih := diskTaylor_wordPolyS w
      simp only [wordPolyS] at ih ⊢
      simp only [wordVal]
      rw [mul_assoc]
      exact (diskTaylor_one 3 5).add
        (((diskTaylor_base_pow (a + 1)).mul (ih.mono (by norm_num) (by norm_num))
          (by norm_num)).three_mul)

/-- `(2 + 9s)^6` has shape `(3, 5)`: its quadratic coefficient `81·15·16` has valuation `5`. -/
theorem diskTaylor_base_six : DiskTaylor 3 5 ((2 + 9 * X : ℤ[X]) ^ 6) :=
  ⟨64, 64, 80 + 480 * X + 1620 * X ^ 2 + 2916 * X ^ 3 + 2187 * X ^ 4, by simp; ring⟩

/-- For `3 ∣ e`, `(2 + 9s)^{2e}` has shape `(3, 5)`. -/
theorem diskTaylor_base_pow_two_mul {e : ℕ} (he : 3 ∣ e) :
    DiskTaylor 3 5 ((2 + 9 * X : ℤ[X]) ^ (2 * e)) := by
  obtain ⟨m, rfl⟩ := he
  rw [show 2 * (3 * m) = 6 * m by ring, pow_mul]
  exact diskTaylor_base_six.pow (by norm_num) m

/-- The collision polynomial of a fresh pair with gap difference `2e`, in the disk variable `s`. -/
noncomputable def pairPolyS (e : ℕ) (w w' : List ℕ) : ℤ[X] :=
  wordPolyS w - (2 + 9 * X : ℤ[X]) ^ (2 * e) * wordPolyS w'

theorem eval_pairPolyS (e : ℕ) (w w' : List ℕ) (s : ℤ) :
    (pairPolyS e w w').eval s =
      wordVal (2 + 9 * s) w - (2 + 9 * s) ^ (2 * e) * wordVal (2 + 9 * s) w' := by
  simp [pairPolyS, eval_wordPolyS]

/-- **For `3 ∣ e` the pair polynomial has Taylor shape `(3, 5)` on the disk.** -/
theorem diskTaylor_pairPolyS {e : ℕ} (he : 3 ∣ e) (w w' : List ℕ) :
    DiskTaylor 3 5 (pairPolyS e w w') :=
  (diskTaylor_wordPolyS w).sub ((diskTaylor_base_pow_two_mul he).mul (diskTaylor_wordPolyS w')
    (by norm_num))

/-! ### The low strata of a degenerate gap -/

theorem diskCount_le_pow (e n : ℕ) (w w' : List ℕ) : diskCount e n w w' ≤ 3 ^ n := by
  unfold diskCount
  exact (card_filter_le _ _).trans (card_range _).le

theorem diskCount_eq_card_pairPolyS (e n : ℕ) (w w' : List ℕ) :
    diskCount e n w w' =
      ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
        (pairPolyS e w w').eval (s : ℤ))).card := by
  unfold diskCount
  simp only [eval_pairPolyS]

/-- **Low strata of a degenerate gap.**  For `3 ∣ e`, a pair whose linear disk coefficient is not
divisible by `3^5` (`v_3 h'(2) ≤ 2`, the strata `τ = 1, 2` of lap 29) collides mod `3^{n+1}` for at
most `27` of the `3^n` disk parameters, so it contributes at most `81` to the disk mean. -/
@[blueprint (title := "Objective B: for 3 | e, a word pair outside the high stratum collides for at most 27 disk parameters (contribution at most 81, uniformly in the depth)")]
theorem diskCount_le_of_low {e : ℕ} (he : 3 ∣ e) (n : ℕ) (w w' : List ℕ)
    (hlow : ¬ (3 : ℤ) ^ 5 ∣ (pairPolyS e w w').coeff 1) : diskCount e n w w' ≤ 27 := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · refine (diskCount_le_pow e n w w').trans ?_
    calc 3 ^ n ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn.le
      _ = 27 := by norm_num
  obtain ⟨c, d, G, hF⟩ := diskTaylor_pairPolyS he w w'
  have hc1 := DiskTaylor.coeff_one hF
  rw [diskCount_eq_card_pairPolyS]
  by_cases h3 : (3 : ℤ) ∣ d
  · obtain ⟨u, rfl⟩ := h3
    have hu : ¬ (3 : ℤ) ∣ u := by
      rintro ⟨v, rfl⟩; apply hlow; rw [hc1]; exact ⟨v, by ring⟩
    have hF' : pairPolyS e w w' = C c + C u * 3 ^ 4 * X + 3 ^ (4 + 1) * (X ^ 2 * G) := by
      rw [hF]; simp only [map_mul]; have : (C (3 : ℤ)) = 3 := rfl
      rw [this]; ring
    refine (card_roots_le_of_taylor hF' hu (L := n + 1) (by omega) n).trans ?_
    split_ifs
    · rw [show n + 4 - (n + 1) = 3 by omega]; norm_num
    · norm_num
  · have hF' : pairPolyS e w w' = C c + C d * 3 ^ 3 * X + 3 ^ (3 + 1) * (X ^ 2 * (3 * G)) := by
      rw [hF]; ring
    refine (card_roots_le_of_taylor hF' h3 (L := n + 1) (by omega) n).trans ?_
    split_ifs
    · rw [show n + 3 - (n + 1) = 2 by omega]; norm_num
    · norm_num

/-- The disk collision count of gap `e` restricted to the **high stratum**: pairs whose linear disk
coefficient is divisible by `3^5` (`v_3 h'(2) ≥ 3`). -/
noncomputable def diskCollHigh (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

theorem diskColl_term_le_pow (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) ≤
      3 ^ (n + 1) * (wt p.1 * wt p.2) := by
  have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ n := by
    exact_mod_cast diskCount_le_pow e n _ _
  have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
      3 ^ (n + 1) := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  calc _ ≤ wt p.1 * wt p.2 * 3 ^ (n + 1) := mul_le_mul_of_nonneg_left h3 hw
    _ = _ := by ring

theorem summable_diskColl_term (e n : ℕ) :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n)) :=
  Summable.of_nonneg_of_le (diskColl_term_nonneg e n) (diskColl_term_le_pow e n)
    ((hasSum_wt_prod n).summable.mul_left _)

theorem diskCollHigh_term_nonneg (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    0 ≤ wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  have := wt_nonneg p.1; have := wt_nonneg p.2
  split_ifs <;> positivity

theorem diskCollHigh_term_le (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      wt p.1 * wt p.2 *
        ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) := by
  split_ifs
  · exact le_rfl
  · rw [mul_zero]; exact diskColl_term_nonneg e n p

theorem summable_diskCollHigh_term (e n : ℕ) :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) :=
  Summable.of_nonneg_of_le (diskCollHigh_term_nonneg e n) (diskCollHigh_term_le e n)
    (summable_diskColl_term e n)

theorem diskColl_term_le_low_add_high {e : ℕ} (he : 3 ∣ e) (n : ℕ)
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) ≤
      81 * (wt p.1 * wt p.2) + wt p.1 * wt p.2 *
        (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
          (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  split_ifs with hh
  · linarith
  · have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 27 := by
      exact_mod_cast diskCount_le_of_low he n _ _ hh
    have h3n : (0 : ℝ) < 3 ^ n := by positivity
    have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤ 81 := by
      rw [div_le_iff₀ h3n, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hc h3n.le]
    rw [mul_zero, add_zero]
    calc _ ≤ wt p.1 * wt p.2 * 81 := mul_le_mul_of_nonneg_left h3 hw
      _ = _ := by ring

/-- **The degenerate gaps reduce to their high stratum.**  For `3 ∣ e`,
`diskColl e n ≤ 81 + diskCollHigh e n` at every depth. -/
@[blueprint (title := "Objective B: for 3 | e the disk collision count is at most 81 plus its high stratum (v_3 h'(2) at least 3)")]
theorem diskColl_le_low_add_high {e : ℕ} (he : 3 ∣ e) (n : ℕ) :
    diskColl e n ≤ 81 + diskCollHigh e n := by
  unfold diskColl diskCollHigh
  have hs81 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 81 * (wt p.1 * wt p.2)) :=
    (hasSum_wt_prod n).summable.mul_left 81
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (81 * (wt p.1 * wt p.2) + wt p.1 * wt p.2 *
        (if (3 : ℤ) ^ 5 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1 then
          (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) :=
        Summable.tsum_le_tsum (diskColl_term_le_low_add_high he n) (summable_diskColl_term e n)
          (hs81.add (summable_diskCollHigh_term e n))
    _ = _ := by
      rw [Summable.tsum_add hs81 (summable_diskCollHigh_term e n), tsum_mul_left,
        (hasSum_wt_prod n).tsum_eq, mul_one]

/-- **Open node (lap 30): the high stratum of the degenerate gaps is polynomially bounded.**

`diskCollHigh e n` keeps the word pairs whose linear disk coefficient `9 h'(2)` is divisible by
`3^5`, i.e. `v_3 h'(2) ≥ 3` (`h = wordVal X w − X^{2e} wordVal X w'`).  Evidence (lap-29 probe,
`e = 3`, `L = 7`, sampled pairs with exact disk counts): stratum `τ = 3` has frequency `0.037` and
mean `3.33`, strata `τ ≥ 4` were empty in the sample; the high stratum carries under `3%` of the
disk mass `≈ 4.2`.  Lap-30 probe (`experiments/collatz_mirror/sibling_l2/high_stratum.py`, 10–20k sampled pairs, exact disk counts
by digit lifting; control `e = 1`: `1.94`, theorem `≤ 9`): high-stratum share of `diskColl`
`e = 3`: `0.19 / 4.36` (`n = 7`), `0.43 / 4.62` (`n = 9`), `0.29 / 4.70` (`n = 11`); `e = 6`:
`0.41 / 4.11`, `e = 9`: `1.73 / 5.70` (`n = 9`).  The derivative tail alone is critical
(`P(τ ≥ k)` ratios `0.27, 0.31, 0.31`), so the value condition must be used.  Difficulty: it is the joint tail of `(v_3 h(2), v_3 h'(2))` over word pairs
(both conditions must hold for a pair to stay non-transversal), and the two certificate types tried
in lap 29 (sup over carries; `L²` on the joint law) are critical; the adversary follows
synchronized pairs, whose frozen carries an honest proof must control.  Implies
`DegenerateGapBounded` (`degenerateGapBounded_of_high`), hence `DiskMeanBounded`. -/
def HighStratumBounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollHigh e n ≤ C * (e + 1)

/-- **Edge: `HighStratumBounded → DegenerateGapBounded`.**  The gaps prime to 3 are bounded by `9`
(`diskColl_le_nine`), the low strata of the degenerate gaps by `81` (`diskColl_le_low_add_high`). -/
@[blueprint (title := "Objective B: DegenerateGapBounded follows from the high-stratum bound")]
theorem degenerateGapBounded_of_high (h : HighStratumBounded) : DegenerateGapBounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨81 + |C|, fun e n => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hCa : C * (e + 1) ≤ |C| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hA : (0 : ℝ) ≤ |C| := abs_nonneg C
  by_cases he : 3 ∣ e
  · have := diskColl_le_low_add_high he n
    have := hC e n he
    nlinarith
  · have := diskColl_le_nine he n
    nlinarith

/-- **`HighStratumBounded` closes objective B**: the disk mean of the sibling second moment is
bounded. -/
theorem diskMeanBounded_of_high (h : HighStratumBounded) : DiskMeanBounded :=
  diskMeanBounded_of_degenerate (degenerateGapBounded_of_high h)

end NormalNumbers.CollatzMirror.Sibling
