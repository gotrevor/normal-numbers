/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.QuadAlpha

/-!
# The very deep stratum: linear and height-7 parts closed (lane G, lap 33)

`VeryDeep` (`3^6 ∣ c_1`, `3^7 ∣ c_2`) splits as

* `Lin6`: `v_3(c_1) = 6`.  Then `F' ≡ c_1 mod 3^7` on the whole disk
  (`deriv_eval_sub_coeff_one_dvd`), so in each residue class mod 3 the roots are simple
  (`dvd_sub_of_linear_class`): at most `3^{n−(n+1−6)}` per class, contribution `≤ 2187`
  (`diskCollOf_lin6_le`).
* `QuadA 7`: `3^7 ∣ c_1`, `v_3(c_2) = 7`, `3^7 ∣ c_3`: bounded by `diskCollQuadA_le`.
* `Cubic7`: `3^7 ∣ c_1`, `3^7 ∣ c_2`, `v_3(c_3) = 6` (only possible when `v_3(e) = 1`; the probe
  `vdeep.py` finds `v_3 c_3 ≥ 7` for every very deep pair at `e = 9, 27`).
* `Deep8`: `3^7 ∣ c_1`, `3^8 ∣ c_2`, `3^7 ∣ c_3`.

`veryDeepBounded_of_cubic7_deep8`: `VeryDeepBounded ⟸ Cubic7Bounded ∧ Deep8Bounded`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

open Classical in
/-- The disk collision count restricted to a stratum `P`. -/
noncomputable def diskCollOf (P : ℕ → List ℕ → List ℕ → Prop) (e n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if P e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)

/-- `v_3(c_1) = 6`, `3^7 ∣ c_2`. -/
def Lin6 (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff 1 ∧ ¬ (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 1 ∧
    (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 2

/-- `3^7 ∣ c_1`, `3^7 ∣ c_2`, `v_3(c_3) = 6`. -/
def Cubic7 (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 2 ∧
    ¬ (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 3

/-- `3^7 ∣ c_1`, `3^8 ∣ c_2`, `3^7 ∣ c_3`. -/
def Deep8 (e : ℕ) (w w' : List ℕ) : Prop :=
  (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 1 ∧ (3 : ℤ) ^ 8 ∣ (pairPolyS e w w').coeff 2 ∧
    (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 3

/-! ### The linear part -/

/-- **Simple roots in a class.**  In local cubic form with `3 ∣ u` and linear coefficient of exact
valuation `α`, a root `s₀` and a root `s ≡ s₀ mod 3` are congruent mod `3^{L−α}`. -/
theorem dvd_sub_of_linear_class {F H : ℤ[X]} {V lam u w s₀ : ℤ} {α : ℕ}
    (hF : LocalCub F V lam u w s₀ α H) (h3u : (3 : ℤ) ∣ u) {l : ℤ} (hlam : lam = 3 ^ α * l)
    (hl : ¬ (3 : ℤ) ∣ l) {L : ℕ} (hαL : α ≤ L) (hV : (3 : ℤ) ^ L ∣ V) {s : ℤ}
    (hs : (3 : ℤ) ^ L ∣ F.eval s) (hx : (3 : ℤ) ∣ s - s₀) : (3 : ℤ) ^ (L - α) ∣ s - s₀ := by
  obtain ⟨u', rfl⟩ := h3u
  obtain ⟨t, ht⟩ := hx
  have hdiff : F.eval s - V = 3 ^ α * ((s - s₀) * (l + 3 * (u' * (s - s₀) + w * t * (s - s₀) +
      (s - s₀) ^ 3 * H.eval s))) := by
    rw [hF s, hlam]; linear_combination (3 ^ α * w * (s - s₀) ^ 2) * ht
  have hW3 : ¬ (3 : ℤ) ∣ l + 3 * (u' * (s - s₀) + w * t * (s - s₀) + (s - s₀) ^ 3 * H.eval s) :=
    fun hd => hl ((dvd_add_left (dvd_mul_right 3 _)).1 hd)
  have hL : (3 : ℤ) ^ L = 3 ^ α * 3 ^ (L - α) := by
    rw [← pow_add]; congr 1; omega
  have hD : (3 : ℤ) ^ α * 3 ^ (L - α) ∣ 3 ^ α * ((s - s₀) * (l + 3 * (u' * (s - s₀) +
      w * t * (s - s₀) + (s - s₀) ^ 3 * H.eval s))) := by
    rw [← hL, ← hdiff]; exact dvd_sub hs hV
  have hD2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ α ≠ 0)).1 hD
  have hcop : IsCoprime ((3 : ℤ) ^ (L - α))
      (l + 3 * (u' * (s - s₀) + w * t * (s - s₀) + (s - s₀) ^ 3 * H.eval s)) :=
    ((Int.prime_three.coprime_iff_not_dvd).2 hW3).pow_left
  exact hcop.dvd_of_dvd_mul_right hD2

/-- `F' ≡ c_1 mod 3^7` on the disk when `3^7 ∣ c_2`. -/
theorem deriv_eval_sub_coeff_one_dvd {e : ℕ} {w w' : List ℕ}
    (h2 : (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').coeff 2) (s : ℤ) :
    (3 : ℤ) ^ 7 ∣ (pairPolyS e w w').derivative.eval s - (pairPolyS e w w').coeff 1 := by
  have : C ((3 : ℤ) ^ 7) ∣ (pairPolyS e w w').derivative - C ((pairPolyS e w w').coeff 1) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, coeff_derivative, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · exact dvd_mul_of_dvd_left h2 _
      · rcases n with _ | n
        · have h6 : (3 : ℤ) ^ 6 ∣ (pairPolyS e w w').coeff (0 + 1 + 1 + 1) :=
            dvd_trans (pow_dvd_pow 3 (by norm_num)) (three_pow_dvd_coeff_pairPolyS e _ w w')
          have h3 : (3 : ℤ) ∣ ((((0 + 1 + 1 : ℕ)) : ℤ) + 1) := ⟨1, by norm_num⟩
          have := mul_dvd_mul h6 h3
          rwa [← pow_succ] at this
        · exact dvd_mul_of_dvd_left
            (dvd_trans (pow_dvd_pow 3 (by omega)) (three_pow_dvd_coeff_pairPolyS e _ w w')) _
  have h := C_dvd_eval this s
  simpa using h

/-- **The linear part of the very deep stratum**: at most `3^{n−(n+1−6)}` roots per class mod 3. -/
theorem diskCount_le_of_lin6 {e : ℕ} (n : ℕ) {w w' : List ℕ} (hq : Lin6 e w w') :
    diskCount e n w w' ≤ 3 * 3 ^ (n - (n + 1 - 6)) := by
  obtain ⟨⟨l₀, hl₀⟩, h7, ⟨c', hc'⟩⟩ := hq
  have hl₀3 : ¬ (3 : ℤ) ∣ l₀ := fun ⟨t, ht⟩ => h7 ⟨t, by rw [hl₀, ht]; ring⟩
  -- every root has a local cubic form with linear coefficient of exact valuation 6
  have hclass : ∀ s s' : ℕ, (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').eval (s : ℤ) →
      (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').eval (s' : ℤ) → s % 3 = s' % 3 →
      s % 3 ^ (n + 1 - 6) = s' % 3 ^ (n + 1 - 6) := by
    intro s s' hs hs' hmod
    obtain ⟨m, hm⟩ := hasseDeriv_two_pairPolyS_sub_seven e w w' (s : ℤ)
    have h2 : (hasseDeriv 2 (pairPolyS e w w')).eval (s : ℤ) = 3 ^ 6 * (3 * (m + c')) := by
      linear_combination hm + hc'
    obtain ⟨w₃, hw₃⟩ := hasseDeriv_pairPolyS_dvd e 3 w w' (s : ℤ)
    obtain ⟨H, hH⟩ := localCub_of_taylor (pairPolyS e w w') (s : ℤ) h2 hw₃ fun k hk =>
      dvd_trans (pow_dvd_pow 3 (by omega)) (hasseDeriv_pairPolyS_dvd e k w w' (s : ℤ))
    obtain ⟨z, hz⟩ := deriv_eval_sub_coeff_one_dvd (e := e) (w := w) (w' := w')
      ⟨c', hc'⟩ (s : ℤ)
    have hlam : (pairPolyS e w w').derivative.eval (s : ℤ) = 3 ^ 6 * (l₀ + 3 * z) := by
      linear_combination hz + hl₀
    rcases Nat.lt_or_ge n 6 with hn | hn
    · rw [show n + 1 - 6 = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one]
    have hx : (3 : ℤ) ∣ (s' : ℤ) - s := ⟨((s' / 3 : ℕ) : ℤ) - ((s / 3 : ℕ) : ℤ), by omega⟩
    have hd := dvd_sub_of_linear_class hH ⟨m + c', rfl⟩ hlam (three_not_dvd_unit_add hl₀3)
      (by omega : 6 ≤ n + 1) hs hs' hx
    have : s ≡ s' [MOD 3 ^ (n + 1 - 6)] := by
      rw [Nat.modEq_iff_dvd]; push_cast; exact hd
    exact this
  rw [diskCount_eq_card_pairPolyS]
  refine (card_filter_le_three_classes _ n).trans ?_
  have hcl : ∀ ρ : ℕ, ((range (3 ^ n)).filter (fun s : ℕ => s % 3 = ρ ∧
      (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').eval (s : ℤ))).card ≤ 3 ^ (n - (n + 1 - 6)) := by
    intro ρ
    refine card_le_of_modEq_pow (fun s hs => (mem_filter.1 hs).1) ?_
    intro s hs s' hs'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hs'
    exact hclass s s' h2 h2' (h1.trans h1'.symm)
  have := hcl 0; have := hcl 1; have := hcl 2
  omega

open Classical in
/-- **The linear part of the very deep stratum contributes at most `2187`.** -/
theorem diskCollOf_lin6_le (e n : ℕ) : diskCollOf Lin6 e n ≤ 2187 := by
  unfold diskCollOf
  have hs : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 2187 * (wt p.1 * wt p.2)) :=
    (hasSum_wt_prod n).summable.mul_left 2187
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if Lin6 e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      2187 * (wt p.1 * wt p.2) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    split_ifs with hq
    · have hc := diskCount_le_of_lin6 n hq
      have h5 : 3 * 3 ^ (n - (n + 1 - 6)) ≤ 729 := by
        have : 3 ^ (n - (n + 1 - 6)) ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hc' : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 729 := by
        exact_mod_cast hc.trans h5
      have h3n : (0 : ℝ) < 3 ^ n := by positivity
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          2187 := by
        rw [div_le_iff₀ h3n, pow_succ]; nlinarith
      calc _ ≤ wt p.1 * wt p.2 * 2187 := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [mul_zero]; positivity
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), 2187 * (wt p.1 * wt p.2) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (Lin6 e) e n) hs
    _ = 2187 := by rw [tsum_mul_left, (hasSum_wt_prod n).tsum_eq, mul_one]

/-! ### The split -/

open Classical in
theorem diskCollVeryDeep_term_le (e n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    wt p.1 * wt p.2 * (if VeryDeep e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
    wt p.1 * wt p.2 * (if Lin6 e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
    wt p.1 * wt p.2 * (if QuadA 7 e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
    wt p.1 * wt p.2 * (if Cubic7 e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) +
    wt p.1 * wt p.2 * (if Deep8 e (List.ofFn p.1) (List.ofFn p.2) then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) := by
  have h1 := stratum_term_nonneg (Lin6 e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have h2 := stratum_term_nonneg (QuadA 7 e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have h3 := stratum_term_nonneg (Cubic7 e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have h4 := stratum_term_nonneg (Deep8 e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have hT := stratum_term_le (VeryDeep e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hv : VeryDeep e (List.ofFn p.1) (List.ofFn p.2)
  · obtain ⟨hc1, hc2⟩ := hv
    have key : ∀ Q : Prop, Q → wt p.1 * wt p.2 *
        ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n) ≤
        wt p.1 * wt p.2 * (if Q then
          (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) :=
      fun Q hQ => by rw [if_pos hQ]
    rw [if_pos ⟨hc1, hc2⟩]
    by_cases h7 : (3 : ℤ) ^ 7 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1
    · by_cases h37 : (3 : ℤ) ^ 7 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 3
      · by_cases h8 : (3 : ℤ) ^ 8 ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 2
        · have := key _ (show Deep8 e (List.ofFn p.1) (List.ofFn p.2) from ⟨h7, h8, h37⟩)
          linarith
        · have := key _ (show QuadA 7 e (List.ofFn p.1) (List.ofFn p.2) from ⟨h7, hc2, h8, h37⟩)
          linarith
      · have := key _ (show Cubic7 e (List.ofFn p.1) (List.ofFn p.2) from ⟨h7, hc2, h37⟩)
        linarith
    · have := key _ (show Lin6 e (List.ofFn p.1) (List.ofFn p.2) from ⟨hc1, h7, hc2⟩)
      linarith
  · rw [if_neg hv, mul_zero]; linarith

open Classical in
/-- `diskCollVeryDeep ≤ Lin6 + QuadA 7 + Cubic7 + Deep8`. -/
theorem diskCollVeryDeep_le_split (e n : ℕ) :
    diskCollVeryDeep e n ≤ diskCollOf Lin6 e n + diskCollQuadA 7 e n + diskCollOf Cubic7 e n +
      diskCollOf Deep8 e n := by
  unfold diskCollVeryDeep diskCollOf diskCollQuadA
  have s1 := summable_stratum_term (Lin6 e) e n
  have s2 := summable_stratum_term (QuadA 7 e) e n
  have s3 := summable_stratum_term (Cubic7 e) e n
  have s4 := summable_stratum_term (Deep8 e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3,
    ← Summable.tsum_add ((s1.add s2).add s3) s4]
  exact Summable.tsum_le_tsum (diskCollVeryDeep_term_le e n)
    (summable_stratum_term (VeryDeep e) e n) (((s1.add s2).add s3).add s4)

/-- **Open node (lap 33): the cubic stratum at height 7.**  `Cubic7`: `3^7 ∣ c_1`, `3^7 ∣ c_2`,
`v_3(c_3) = 6`; only possible when `v_3(e) = 1` (probe: every very deep pair at `e = 9, 27` has
`v_3 c_3 ≥ 7`).  `F''` has slope valuation `7` (`6 c_3`), so the disk carries a Hensel
inflection point `t`; the local form there is `V + W x + 3^6 u x³ + ⋯`.  Probe (`vdeep.py`,
`e = 3`, `n = 9`, 100k pairs): very deep mass `0` (`v_3 c_3 = 6` for all such pairs).  Mechanism:
joint digit tail of `(W, V)`; see `VeryDeepBounded`. -/
def Cubic7Bounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollOf Cubic7 e n ≤ C * (e + 1)

/-- **Open node (lap 33): the stratum of Newton height `≥ 7` beyond the quadratic type.**
`Deep8`: `3^7 ∣ c_1`, `3^8 ∣ c_2`, `3^7 ∣ c_3`.  Probe (`vdeep.py`, `n = 9`, 100k): `e = 27`:
`(v_3 c_3, v_3 c_2) = (8, 8)` mass `0.270`, `(8, ≥ 10)` `0.022`; `e = 9`: `≤ 0.015`.  For
`v_3(e) ≥ 2` the Weierstrass degree can reach `3^{v_3 e}`; a uniform mechanism is needed (peeling
strata does not terminate in `v_3 e`). -/
def Deep8Bounded : Prop := ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskCollOf Deep8 e n ≤ C * (e + 1)

/-- **Edge: the very deep stratum rests on `Cubic7` and `Deep8`.** -/
@[blueprint (title := "Objective B: VeryDeepBounded follows from Cubic7Bounded and Deep8Bounded (the linear and height-7 quadratic parts are bounded unconditionally)")]
theorem veryDeepBounded_of_cubic7_deep8 (hc : Cubic7Bounded) (hd : Deep8Bounded) :
    VeryDeepBounded := by
  obtain ⟨A, hA⟩ := hc
  obtain ⟨B, hB⟩ := hd
  refine ⟨2187 + (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27) + |A| + |B|, fun e n he => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have h0 := diskCollVeryDeep_le_split e n
  have h1 := diskCollOf_lin6_le e n
  have h2 := diskCollQuadA_le (α := 7) (by norm_num) le_rfl e n
  have h3 := hA e n he
  have h4 := hB e n he
  have hAa : A * (e + 1) ≤ |A| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have hBa : B * (e + 1) ≤ |B| * (e + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have hK : (0 : ℝ) ≤ 2187 + (3 ^ 9 + 486 * (9 / 5) ^ 8 * 27) := by positivity
  have hA0 := abs_nonneg A
  have hB0 := abs_nonneg B
  nlinarith

/-- **`DiskMeanBounded` now rests on `Cubic7Bounded` and `Deep8Bounded`.** -/
theorem diskMeanBounded_of_cubic7_deep8 (hc : Cubic7Bounded) (hd : Deep8Bounded) :
    DiskMeanBounded :=
  diskMeanBounded_of_veryDeep (veryDeepBounded_of_cubic7_deep8 hc hd)

end NormalNumbers.CollatzMirror.Sibling
