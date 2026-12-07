/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DiskTransversality
import NormalNumbers.CollatzMirror.SiblingWords

/-!
# The disk mean of the sibling second moment, gap by gap (lane G, lap 29, objective B)

For a multiplier `r ≡ 2 mod 3` the sibling unit second moment splits over the first disagreement
of two independent valuation words (`sibUnitMass_succ_eq`, proved; word sums in `SiblingWords.lean`):

    U_{n+1}(r) = 2 Σ_{e ≥ 1} 4^{-e} F^{(r)}_n(2e),
    F^{(r)}_n(d) = Σ_{w,w'} 2^{-|w|-|w'|} 3^{n+1} [wordVal r w ≡ r^d wordVal r w' mod 3^{n+1}]

(`sibCorr`; odd `d` never collide since `r ≡ −1 mod 3`).  Averaging over the disk `r = 2 + 9s`,
`s < 3^n`, turns `F` into the disk collision count `diskColl e n`, a weighted sum over word pairs
of `3^{n+1} P_s(collision)`.

**Proved.**  `diskColl_le_nine`: for every gap `e` with `3 ∤ e` and every depth `n`,
`diskColl e n ≤ 9`.  This is leaf 1 (`card_fresh_collision_le`) summed over word pairs: those gaps
contribute at most `2 · 9 · Σ_{3 ∤ e} 4^{-e}` to the disk mean of `U`, uniformly in the depth.

**Open.**  `DegenerateGapBounded`: the same with a polynomial loss in `e` for the gaps `3 ∣ e`.
It implies `DiskMeanBounded` (`diskMeanBounded_of_degenerate`, unconditional).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg summable_wt_prod summable_quarter_pow_succ
  tsum_quarter_pow_succ)

/-- `F^{(r)}_n(d)`: the weighted collision density of `wordVal r w` against `r^d wordVal r w'`
modulo `3^{n+1}`, over pairs of words with `n` letters. -/
noncomputable def sibCorr (r n d : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if (3 : ℤ) ^ (n + 1) ∣
        wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)
      then (3 : ℝ) ^ (n + 1) else 0)


/-- The number of disk parameters `s < 3^n` (`r = 2 + 9s`) at which a word pair with gap
difference `2e` collides mod `3^{n+1}`. -/
def diskCount (e n : ℕ) (w w' : List ℕ) : ℕ :=
  ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
    wordVal (2 + 9 * (s : ℤ)) w - (2 + 9 * (s : ℤ)) ^ (2 * e) * wordVal (2 + 9 * (s : ℤ)) w')).card

/-- **The disk collision count** of gap `e` at depth `n`: the mean over `r = 2 + 9s`, `s < 3^n`,
of `F^{(r)}_n(2e)`, written as a weighted sum over word pairs of `3^{n+1} P_s(collision)`. -/
noncomputable def diskColl (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n)

theorem diskCount_le {e : ℕ} (he : ¬ 3 ∣ e) (n : ℕ) (w w' : List ℕ) : diskCount e n w w' ≤ 3 := by
  rcases n with _ | n
  · unfold diskCount
    calc _ ≤ (range (3 ^ 0)).card := card_filter_le _ _
      _ ≤ 3 := by simp
  · unfold diskCount
    refine (card_fresh_collision_le he w w' (L := n + 1 + 1) (by omega) (n + 1)).trans ?_
    split_ifs
    · rw [show n + 1 + 2 - (n + 1 + 1) = 1 by omega]; norm_num
    · norm_num

theorem diskColl_term_nonneg (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    0 ≤ wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) := by
  have := wt_nonneg p.1; have := wt_nonneg p.2; positivity

theorem diskColl_term_le {e : ℕ} (he : ¬ 3 ∣ e) (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) ≤
      9 * (wt p.1 * wt p.2) := by
  have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 := by
    exact_mod_cast diskCount_le he n _ _
  have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
  have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤ 9 := by
    rw [div_le_iff₀ (by positivity), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hc h3n]
  calc _ ≤ wt p.1 * wt p.2 * 9 := mul_le_mul_of_nonneg_left h3 hw
    _ = _ := by ring

/-- **Gaps prime to 3 contribute at most 9 to the disk mean, at every depth.** -/
@[blueprint (title := "Objective B: the disk collision count of every gap e prime to 3 is at most 9, uniformly in the depth")]
theorem diskColl_le_nine {e : ℕ} (he : ¬ 3 ∣ e) (n : ℕ) : diskColl e n ≤ 9 := by
  unfold diskColl
  have hs : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 9 * (wt p.1 * wt p.2)) :=
    (hasSum_wt_prod n).summable.mul_left 9
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), 9 * (wt p.1 * wt p.2) :=
        Summable.tsum_le_tsum (diskColl_term_le he n)
          (Summable.of_nonneg_of_le (diskColl_term_nonneg e n) (diskColl_term_le he n) hs) hs
    _ = 9 := by rw [tsum_mul_left, (hasSum_wt_prod n).tsum_eq, mul_one]

/-- **Open node (lap 29): the degenerate gaps `3 ∣ e` have disk collision count polynomial in
`e`.**

Evidence (numerical probe, lap 29; sampled fresh pairs, exact
counts over the disk): mean of `3^L P_s` over pairs is `4.03` (`e = 3, L = 6`), `4.18`
(`e = 3, L = 7`), `5.05` (`e = 9, L = 6`); control `e = 1`: `1.90` (bounded by `9`, the theorem).
Stratified by `τ = v_3(h'(2))`: `τ = 1, 2` follow the Hensel value `3^{2+τ}[3^{2+τ} ∣ h(2)]`
exactly; `τ ≥ 3` strata carry less than `3%` of the mass.

Difficulty.  Proved: `τ ≤ 1` strata (`card_disk_roots_le`).  Unproved: a tail bound for
`(v_3 h(x), v_3 h'(x))` over word pairs.  Refuted mechanism (lap 29): a sup-over-carries finite
digit certificate.  Its rate tends to the critical `1/3` from above (joint `h, h'` digits:
`65/189` at precision 1, `0.334` at precision 2; `h` alone: `5/9`, `0.411`, `0.394` at precision
1, 2, 3, the first recovering lap 26's `5/3`), because the adversary can follow synchronized
pairs (`A_i = B_i`), which the true process leaves at rate `≈ 1/9`.  Also refuted: `L²`
(Cauchy–Schwarz) on the joint law of `(W(2), W'(2))`, where `3^τ ‖p_{(τ+2, τ)}‖² = 0.556, 0.714,
0.729, 0.736` (`τ = 0..3`, exact laws): critical, because two words with agreeing letters collide
in value and derivative at rate `1/3` per letter.  Synchronized pairs carry only `≈ 10%` of the
true degenerate mass. -/
def DegenerateGapBounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, diskColl e n ≤ C * (e + 1)


/-! ### Assembly: `DegenerateGapBounded` (with the identity) gives `DiskMeanBounded` -/

/-- The disk at depth `n`: `r < 3^{n+1}` with `r ≡ 2 mod 9`. -/
def diskSet (n : ℕ) : Finset ℕ := (range (3 ^ (n + 1))).filter (fun r => r % 9 = 2)

theorem diskSet_succ_eq (n : ℕ) : diskSet (n + 1) = (range (3 ^ n)).image (fun s => 2 + 9 * s) := by
  have h9 : 3 ^ (n + 1 + 1) = 9 * 3 ^ n := by rw [pow_succ, pow_succ]; ring
  ext r
  simp only [diskSet, mem_filter, mem_range, mem_image, h9]
  constructor
  · rintro ⟨hr, hm⟩
    exact ⟨r / 9, by omega, by omega⟩
  · rintro ⟨s, hs, rfl⟩
    omega

theorem card_diskSet_succ (n : ℕ) : (diskSet (n + 1)).card = 3 ^ n := by
  rw [diskSet_succ_eq, card_image_of_injective _ (fun a b h => by omega), card_range]

theorem sibCorr_term_nonneg (r n d : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    0 ≤ wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ (n + 1) ∣
          wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)
        then (3 : ℝ) ^ (n + 1) else 0) := by
  have := wt_nonneg p.1; have := wt_nonneg p.2
  split_ifs <;> positivity

theorem sibCorr_term_le (r n d : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ (n + 1) ∣
          wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)
        then (3 : ℝ) ^ (n + 1) else 0) ≤ 3 ^ (n + 1) * (wt p.1 * wt p.2) := by
  have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]; positivity

theorem summable_sibCorr_term (r n d : ℕ) :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ (n + 1) ∣
          wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)
        then (3 : ℝ) ^ (n + 1) else 0)) :=
  Summable.of_nonneg_of_le (sibCorr_term_nonneg r n d) (sibCorr_term_le r n d)
    ((hasSum_wt_prod n).summable.mul_left _)

theorem sibCorr_nonneg (r n d : ℕ) : 0 ≤ sibCorr r n d :=
  tsum_nonneg (sibCorr_term_nonneg r n d)

theorem sibCorr_le (r n d : ℕ) : sibCorr r n d ≤ 3 ^ (n + 1) := by
  calc sibCorr r n d ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), 3 ^ (n + 1) * (wt p.1 * wt p.2) :=
        Summable.tsum_le_tsum (sibCorr_term_le r n d) (summable_sibCorr_term r n d)
          ((hasSum_wt_prod n).summable.mul_left _)
    _ = 3 ^ (n + 1) := by rw [tsum_mul_left, (hasSum_wt_prod n).tsum_eq, mul_one]

/-! ### The sibling first-disagreement identity -/

theorem natCast_wordVal (r : ℕ) : ∀ l : List ℕ, ((wordVal r l : ℕ) : ℤ) = wordVal (r : ℤ) l
  | [] => by simp [wordVal]
  | a :: l => by simp [wordVal, natCast_wordVal r l]

/-- `T_n(a, a + d) = F_n(d)`. -/
theorem twoCorr_add {r : ℕ} (hr : r % 3 = 2) (n a d : ℕ) :
    twoCorr r n a (a + d) = sibCorr r n d := by
  unfold twoCorr sibCorr
  refine tsum_congr fun p => ?_
  have e : (r : ℤ) ^ (a + 1) * (sibK r p.1 : ℤ) - (r : ℤ) ^ (a + d + 1) * (sibK r p.2 : ℤ)
      = (r : ℤ) ^ (a + 1) *
        (wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)) := by
    simp only [sibK, natCast_wordVal]; ring
  have hiff : (((3 ^ (n + 1) : ℕ) : ℤ) ∣
      (r : ℤ) ^ (a + 1) * (sibK r p.1 : ℤ) - (r : ℤ) ^ (a + d + 1) * (sibK r p.2 : ℤ)) ↔
      ((3 : ℤ) ^ (n + 1) ∣
        wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)) := by
    rw [e, dvd_iff_of_coprime_three hr]
    push_cast
    rfl
  by_cases hB : (3 : ℤ) ^ (n + 1) ∣
      wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2)
  · rw [if_pos (hiff.2 hB), if_pos hB]; push_cast; rfl
  · rw [if_neg (mt hiff.1 hB), if_neg hB]

theorem twoCorr_symm (r n a a' : ℕ) : twoCorr r n a a' = twoCorr r n a' a := by
  unfold twoCorr
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  show wt p.2 * wt p.1 * (if ((3 ^ (n + 1) : ℕ) : ℤ) ∣
      (r : ℤ) ^ (a + 1) * (sibK r p.2 : ℤ) - (r : ℤ) ^ (a' + 1) * (sibK r p.1 : ℤ)
      then ((3 ^ (n + 1) : ℕ) : ℝ) else 0) = _
  have hiff : (((3 ^ (n + 1) : ℕ) : ℤ) ∣
      (r : ℤ) ^ (a + 1) * (sibK r p.2 : ℤ) - (r : ℤ) ^ (a' + 1) * (sibK r p.1 : ℤ)) ↔
      (((3 ^ (n + 1) : ℕ) : ℤ) ∣
      (r : ℤ) ^ (a' + 1) * (sibK r p.1 : ℤ) - (r : ℤ) ^ (a + 1) * (sibK r p.2 : ℤ)) := by
    rw [← dvd_neg, neg_sub]
  by_cases hB : ((3 ^ (n + 1) : ℕ) : ℤ) ∣
      (r : ℤ) ^ (a' + 1) * (sibK r p.1 : ℤ) - (r : ℤ) ^ (a + 1) * (sibK r p.2 : ℤ)
  · rw [if_pos (hiff.2 hB), if_pos hB]; ring
  · rw [if_neg (mt hiff.1 hB), if_neg hB]; ring

/-- Odd gaps never collide: `F_n(d) = 0` for odd `d` (`r ≡ −1 mod 3`). -/
theorem sibCorr_odd {r : ℕ} (hr : r % 3 = 2) (n d : ℕ) (hd : d % 2 = 1) : sibCorr r n d = 0 := by
  unfold sibCorr
  refine (tsum_congr fun p => ?_).trans tsum_zero
  rw [if_neg, mul_zero]
  intro h
  have h3 : (3 : ℤ) ∣
      wordVal (r : ℤ) (List.ofFn p.1) - (r : ℤ) ^ d * wordVal (r : ℤ) (List.ofFn p.2) :=
    dvd_trans (dvd_pow_self 3 (by omega)) h
  obtain ⟨m1, e1⟩ := wordVal_int_eq (r : ℤ) (List.ofFn p.1)
  obtain ⟨m2, e2⟩ := wordVal_int_eq (r : ℤ) (List.ofFn p.2)
  have hr1 : (3 : ℤ) ∣ (r : ℤ) - (-1) := by omega
  obtain ⟨c, hc⟩ := dvd_trans hr1 (sub_dvd_pow_sub_pow (r : ℤ) (-1) d)
  have hodd : ((-1 : ℤ)) ^ d = -1 := Odd.neg_one_pow (Nat.odd_iff.2 hd)
  rw [hodd] at hc
  have hrd : (r : ℤ) ^ d = 3 * c - 1 := by linarith
  rw [e1, e2, hrd] at h3
  have e : (1 + 3 * m1) - (3 * c - 1) * (1 + 3 * m2) = 2 + 3 * (m1 - c - 3 * c * m2 + m2) := by ring
  rw [e] at h3
  have := (dvd_add_left (dvd_mul_right (3 : ℤ) _)).1 h3
  norm_num at this

-- v4.36 port: `Real` arithmetic is no longer opaque to this non-`module` file; proof text unchanged
set_option maxHeartbeats 800000 in
/-- **The sibling first-disagreement identity.**  For `r ≡ 2 mod 3` and every `n`,
`U_{n+1}(r) = 2 Σ_{e ≥ 1} 4^{-e} F^{(r)}_n(2e)`.

Proof: `sibUnitMass_succ_eq_double` (Parseval, last-letter invisibility, first-letter split,
diagonal `T_n(a,a) = S_n(3^{n+1})`), then `T_n(a, a+d) = F_n(d)` (`twoCorr_add`), symmetry
(`twoCorr_symm`), odd gaps vanish (`sibCorr_odd`), and `Σ_a 2^{-a-1} 2^{-a-d-2} = 2^{-d-1}/3`.
At `r = 2` this is `unitMass_succ_succ_eq` (lap 27) with `C_n(4^e) = F_n(2e)`. -/
@[blueprint (title := "Sibling first-disagreement identity: U_(n+1)(r) = 2 sum_e 4^(-e) F_n(2e) for every multiplier r = 2 mod 3")]
theorem sibUnitMass_succ_eq {r : ℕ} (hr : r % 3 = 2) (n : ℕ) :
    sibUnitMass r (n + 1) = 2 * ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * sibCorr r n (2 * (e + 1)) := by
  rw [sibUnitMass_succ_eq_double hr]
  set F : ℕ → ℝ := fun d => sibCorr r n d with hF
  set Φ : ℕ × ℕ → ℝ := fun q => letG q * (if q.1 = q.2 then 0 else twoCorr r n q.1 q.2) with hΦ
  have hFn : ∀ d, 0 ≤ F d := fun d => sibCorr_nonneg r n d
  have hFle : ∀ d, F d ≤ 3 ^ (n + 1) := fun d => sibCorr_le r n d
  -- the gap series
  have hAs : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * F (d + 1)) :=
    Summable.of_nonneg_of_le (fun d => mul_nonneg (by positivity) (hFn _))
      (fun d => mul_le_mul_of_nonneg_left (hFle _) (by positivity))
      (summable_half_pow_succ.mul_right _)
  set A := ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * F (d + 1) with hA
  have h4 : HasSum (fun a : ℕ => (1 / 4 : ℝ) ^ (a + 1)) (1 / 3) := by
    have := (summable_quarter_pow_succ).hasSum
    rwa [tsum_quarter_pow_succ] at this
  have hprod : HasSum (fun x : ℕ × ℕ => (1 / 4 : ℝ) ^ (x.1 + 1) * ((1 / 2 : ℝ) ^ (x.2 + 1) * F (x.2 + 1)))
      (1 / 3 * A) :=
    h4.mul hAs.hasSum (Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 4 : ℝ) ^ (a + 1))
      (g := fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * F (d + 1)) h4.summable hAs
      (fun a => by positivity) (fun d => mul_nonneg (by positivity) (hFn _)))
  have hpow : ∀ m d : ℕ, letG (m, m + d + 1) = (1 / 4 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (d + 1) := by
    intro m d
    unfold letG
    dsimp only
    rw [show (1 / 2 : ℝ) ^ (m + d + 1 + 1) = (1 / 2) ^ (m + 1) * (1 / 2) ^ (d + 1) by
      rw [← pow_add]; ring_nf, ← mul_assoc, ← mul_pow]
    norm_num
  have hpow' : ∀ m d : ℕ, letG (m + d + 1, m) = (1 / 4 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (d + 1) := by
    intro m d
    rw [← hpow m d]
    unfold letG
    dsimp only
    ring
  -- the two triangles
  have g1inj : Function.Injective (fun x : ℕ × ℕ => (x.1, x.1 + x.2 + 1)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have g2inj : Function.Injective (fun x : ℕ × ℕ => (x.1 + x.2 + 1, x.1)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have hT1 : HasSum (fun q : ℕ × ℕ => if q.1 < q.2 then Φ q else 0) (1 / 3 * A) := by
    rw [← g1inj.hasSum_iff (fun q hq => by
      rw [if_neg]
      intro hlt
      exact hq ⟨(q.1, q.2 - q.1 - 1), Prod.ext rfl (show q.1 + (q.2 - q.1 - 1) + 1 = q.2 by omega)⟩)]
    convert hprod using 1
    funext x
    simp only [Function.comp_apply, hΦ]
    rw [if_pos (by omega), if_neg (by omega), hpow,
      show x.1 + x.2 + 1 = x.1 + (x.2 + 1) by ring, twoCorr_add hr]
    ring
  have hT2 : HasSum (fun q : ℕ × ℕ => if q.2 < q.1 then Φ q else 0) (1 / 3 * A) := by
    rw [← g2inj.hasSum_iff (fun q hq => by
      rw [if_neg]
      intro hlt
      exact hq ⟨(q.2, q.1 - q.2 - 1), Prod.ext (show q.2 + (q.1 - q.2 - 1) + 1 = q.1 by omega) rfl⟩)]
    convert hprod using 1
    funext x
    simp only [Function.comp_apply, hΦ]
    rw [if_pos (by omega), if_neg (by omega), hpow', twoCorr_symm,
      show x.1 + x.2 + 1 = x.1 + (x.2 + 1) by ring, twoCorr_add hr]
    ring
  have hsplit : Φ = fun q => (if q.1 < q.2 then Φ q else 0) + (if q.2 < q.1 then Φ q else 0) := by
    funext q
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      simp only [hΦ, if_pos h, mul_zero]
    · rw [if_neg (by omega), if_pos h, zero_add]
  have hΦsum : HasSum Φ (1 / 3 * A + 1 / 3 * A) := by
    rw [hsplit]; exact hT1.add hT2
  -- the even/odd reindexing of the gap series
  have hA2 : HasSum (fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * F (2 * (e + 1))) A := by
    have hev : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1) * F (2 * k + 1)) 0 := by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1) * F (2 * k + 1)) = fun _ => 0 := by
        funext k
        simp only [hF]
        rw [sibCorr_odd hr n (2 * k + 1) (by omega), mul_zero]
      rw [this]; exact hasSum_zero
    have hs : Summable (fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * F (2 * (e + 1))) :=
      Summable.of_nonneg_of_le (fun e => mul_nonneg (by positivity) (hFn _))
        (fun e => mul_le_mul_of_nonneg_left (hFle _) (by positivity))
        (summable_quarter_pow_succ.mul_right _)
    have hodd : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1 + 1) * F (2 * k + 1 + 1))
        (∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * F (2 * (e + 1))) := by
      have hfun : (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1 + 1) * F (2 * k + 1 + 1))
          = fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * F (2 * (e + 1)) := by
        funext k
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
        norm_num
      rw [hfun]; exact hs.hasSum
    have htot := HasSum.even_add_odd (f := fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * F (d + 1)) hev hodd
    rw [zero_add] at htot
    have hval : ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * F (2 * (e + 1)) = A := htot.unique hAs.hasSum
    rw [← hval]; exact hs.hasSum
  rw [hΦsum.tsum_eq, hA2.tsum_eq]
  ring

/-- **Averaging over the disk.**  `Σ_{r ∈ disk} F^{(r)}_n(2e) = 3^n · diskColl e n`. -/
theorem sum_diskSet_sibCorr (e n : ℕ) :
    ∑ r ∈ diskSet (n + 1), sibCorr r n (2 * e) = 3 ^ n * diskColl e n := by
  rw [diskSet_succ_eq, sum_image (fun a _ b _ h => by omega)]
  unfold sibCorr diskColl
  rw [← Summable.tsum_finsetSum (fun s _ => summable_sibCorr_term _ n _), ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcard : ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
      wordVal (((2 + 9 * s : ℕ)) : ℤ) (List.ofFn p.1) -
        (((2 + 9 * s : ℕ)) : ℤ) ^ (2 * e) * wordVal (((2 + 9 * s : ℕ)) : ℤ) (List.ofFn p.2))).card
      = diskCount e n (List.ofFn p.1) (List.ofFn p.2) := by
    unfold diskCount
    congr 1
  rw [hcard]
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  field_simp

theorem sibUnitMass_zero (r : ℕ) : sibUnitMass r 0 = 2 := by
  unfold sibUnitMass
  have hu : unitRes 0 = {1, 2} := by decide
  rw [hu]
  norm_num [sibChar, NormalNumbers.ConjecturePoolCollatzFourier.norm_ex]

theorem add_two_le_two_pow (e : ℕ) : (e : ℝ) + 2 ≤ 2 ^ (e + 1) := by
  have : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
  exact_mod_cast (show e + 2 ≤ 2 ^ (e + 1) by omega)

/-- **The edge `DegenerateGapBounded → DiskMeanBounded`** (through the sibling identity
`sibUnitMass_succ_eq`, proved).  Together with `diskColl_le_nine` (the gaps prime
to 3), the transversality route reduces `DiskMeanBounded` to the degenerate gaps `3 ∣ e`. -/
@[blueprint (title := "Objective B: the disk mean of the sibling second moment is bounded once the degenerate gaps are (assembly, via the sibling first-disagreement identity)")]
theorem diskMeanBounded_of_degenerate (h : DegenerateGapBounded) : DiskMeanBounded := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 0
    push_cast at h1
    have h2 : 0 ≤ diskColl 1 0 := tsum_nonneg fun p => by
      have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
    linarith
  refine ⟨2 + 2 * C, fun n => ?_⟩
  rcases n with _ | n
  · simp only [sibUnitMass_zero, sum_const, nsmul_eq_mul]
    have : (0 : ℝ) ≤ ((range (3 ^ (0 + 1))).filter (fun r => r % 9 = 2)).card := by positivity
    nlinarith
  · change ∑ r ∈ diskSet (n + 1), sibUnitMass r (n + 1) ≤ (2 + 2 * C) * (diskSet (n + 1)).card
    rw [card_diskSet_succ]
    have hmem : ∀ r ∈ diskSet (n + 1), r % 3 = 2 := by
      intro r hr
      simp only [diskSet, mem_filter] at hr
      omega
    rw [sum_congr rfl fun r hr => sibUnitMass_succ_eq (hmem r hr) n, ← mul_sum]
    have hsum : ∀ r ∈ diskSet (n + 1), Summable (fun e : ℕ =>
        (1 / 4 : ℝ) ^ (e + 1) * sibCorr r n (2 * (e + 1))) := by
      intro r _
      refine Summable.of_nonneg_of_le (fun e => mul_nonneg (by positivity) (sibCorr_nonneg _ _ _))
        (fun e => mul_le_mul_of_nonneg_left (sibCorr_le r n _) (by positivity))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
          (add_left_injective 1) |>.mul_right _)
    rw [← Summable.tsum_finsetSum hsum]
    simp_rw [← mul_sum, sum_diskSet_sibCorr]
    have hb : ∀ e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n) ≤
        3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) := by
      intro e
      have hd := hC (e + 1) n
      have hd0 : 0 ≤ diskColl (e + 1) n := tsum_nonneg fun p => by
        have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
      have h4 : (1 / 4 : ℝ) ^ (e + 1) = (1 / 2) ^ (e + 1) * (1 / 2) ^ (e + 1) := by
        rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℝ) ^ (e + 1) * ((e + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
        have := add_two_le_two_pow e
        rw [one_div_pow, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
        push_cast; linarith
      have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
      have hp : (0 : ℝ) ≤ (1 / 2) ^ (e + 1) := by positivity
      calc (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n)
          ≤ (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * (C * ((e + 1 : ℕ) + 1))) := by gcongr
        _ = 3 ^ n * C * (1 / 2) ^ (e + 1) * ((1 / 2) ^ (e + 1) * ((e + 1 : ℕ) + 1 : ℝ)) := by
          rw [h4]; ring
        _ ≤ 3 ^ n * C * (1 / 2) ^ (e + 1) * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h3n hC0) hp)
        _ = 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) := mul_one _
    have hg : Summable (fun e : ℕ => 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1)) :=
      ((summable_geometric_two).comp_injective (add_left_injective 1)).mul_left _
    have hl : Summable (fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * (3 ^ n * diskColl (e + 1) n)) :=
      Summable.of_nonneg_of_le (fun e => by
        have hd0 : 0 ≤ diskColl (e + 1) n := tsum_nonneg fun p => by
          have := wt_nonneg p.1; have := wt_nonneg p.2; positivity
        positivity) hb hg
    have htot : ∑' e : ℕ, 3 ^ n * C * (1 / 2 : ℝ) ^ (e + 1) = 3 ^ n * C := by
      rw [tsum_mul_left]
      have : ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) = 1 := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_two]; norm_num
      rw [this, mul_one]
    have := Summable.tsum_le_tsum hb hl hg
    rw [htot] at this
    have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
    push_cast
    nlinarith

end NormalNumbers.CollatzMirror.Sibling
