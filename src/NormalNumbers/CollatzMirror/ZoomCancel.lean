/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomTied

/-!
# The tied level splits by a residue mod 3 (lane G, lap 37)

At the tied level `L = v − 1` (`e = 3^v q`, `3 ∤ q`) the pair is `(p ++ a :: t, p ++ a' :: t')`
with `a ≡ a' mod 2`, `3 ∤ a' − a`.  Writing the zoom identity as `F = Λ W_p + 3^{L+1} r^S H`,
`F(s) − F(s') = 3^{v+2}(s − s')·m` with

  `m ≡ (−1)^{S_p + a}(a − a') − q  (mod 3)`,

because the LTE unit of `Λ` is `≡ q mod 3` (`disk_gap_sub_mod`: `m₁ ≡ q`) and the unit of `H` is
`≡ (−1)^a (a − a') mod 3`.  So of the two classes `a' − a ≡ ±1 mod 3` (given `p`, `a`, `q`)
exactly one cancels; the other, `κ = (−1)^{S_p+a}(a − a') − q ≢ 0`, is transversal with at most
`3^{v+1}` disk roots and carries at most `27` (`diskCollOf_zoomKappa_le`).  This holds for every
`v ≥ 1`, including the `v = 1` problem (`L = 0`).  What is left of the tied level is the
**cancel class** (node `ZoomCancelBounded`; edge `zoomTiedBounded_of_cancel`).

Probe (`zoom3.py`, `n = 8`, 64k pairs): the `κ ≢ 0` class has maximum contribution exactly
`3^{v+2}` (`e = 3, 6, 9, 18, 27, 81`) and mass `0.60–0.71`; the cancel class carries
`1.86, 1.50, 1.70, 1.74, 1.55, 1.47`, flat in `v`.  Control: at levels `L ≤ v − 2` both classes are
transversal (maximum `3^{L+3}`), as `disk_pair_sub_of_trans` proves.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The residue of the LTE unit -/

/-- `x^{3^v} − y^{3^v} = (x − y)·3^v·m` with `m ≡ 1 mod 3`, for `x ≡ y ≡ 1 mod 3`. -/
theorem lte_three_pow_mod {x y : ℤ} (hx : (3 : ℤ) ∣ x - 1) (hy : (3 : ℤ) ∣ y - 1) :
    ∀ v : ℕ, ∃ m : ℤ, x ^ 3 ^ v - y ^ 3 ^ v = (x - y) * 3 ^ v * m ∧ (3 : ℤ) ∣ m - 1
  | 0 => ⟨1, by simp, by norm_num⟩
  | v + 1 => by
      obtain ⟨m, hm, hm3⟩ := lte_three_pow_mod hx hy v
      obtain ⟨d, hd⟩ : (3 : ℤ) ∣ x - y := by
        have := dvd_sub hx hy; rwa [sub_sub_sub_cancel_right] at this
      set X := x ^ 3 ^ v
      set Y := y ^ 3 ^ v
      obtain ⟨a, ha⟩ := three_dvd_pow_sub_one hx (3 ^ v)
      obtain ⟨b, hb⟩ := three_dvd_pow_sub_one hy (3 ^ v)
      obtain ⟨c, hc⟩ := hm3
      refine ⟨m * (X * Y + 3 * d ^ 2 * 9 ^ v * m ^ 2), ?_, ?_⟩
      · have e1 : x ^ 3 ^ (v + 1) = X ^ 3 := by rw [pow_succ, pow_mul]
        have e2 : y ^ 3 ^ (v + 1) = Y ^ 3 := by rw [pow_succ, pow_mul]
        rw [e1, e2]
        have : X ^ 3 - Y ^ 3 = (X - Y) * ((X - Y) ^ 2 + 3 * X * Y) := by ring
        rw [this, hm, hd]
        have h9 : (9 : ℤ) ^ v = 3 ^ v * 3 ^ v := by rw [← mul_pow]; norm_num
        rw [h9]; ring
      · have eX : X = 1 + 3 * a := by linear_combination ha
        have eY : Y = 1 + 3 * b := by linear_combination hb
        have em : m = 1 + 3 * c := by linear_combination hc
        rw [eX, eY, em]
        exact ⟨c + (1 + 3 * c) * (a + b + 3 * a * b + d ^ 2 * 9 ^ v * (1 + 3 * c) ^ 2), by ring⟩

/-- **LTE at 3 with the residue.**  `x^{3^v q} − y^{3^v q} = (x − y)·3^v·m` with `m ≡ q mod 3`,
for `x ≡ y ≡ 1 mod 3`. -/
theorem lte_three_mod {x y : ℤ} (hx : (3 : ℤ) ∣ x - 1) (hy : (3 : ℤ) ∣ y - 1) (v q : ℕ) :
    ∃ m : ℤ, x ^ (3 ^ v * q) - y ^ (3 ^ v * q) = (x - y) * 3 ^ v * m ∧ (3 : ℤ) ∣ m - q := by
  obtain ⟨m, hm, hm3⟩ := lte_three_pow_mod hx hy v
  obtain ⟨M, hM, hM3⟩ := pow_sub_pow_geom_three (three_dvd_pow_sub_one hx (3 ^ v))
    (three_dvd_pow_sub_one hy (3 ^ v)) q
  refine ⟨m * M, ?_, ?_⟩
  · rw [pow_mul, pow_mul, hM, hm]; ring
  · obtain ⟨c, hc⟩ := hm3
    obtain ⟨c', hc'⟩ := hM3
    exact ⟨c * M + c', by linear_combination M * hc + hc'⟩

/-- **The gap factor on the disk, with its residue.**  For `e = 3^v q`:
`(2+9s)^{2e} − (2+9s')^{2e} = 3^{v+2}(s − s')·m` with `m ≡ q mod 3`. -/
theorem disk_gap_sub_mod (v q : ℕ) (s s' : ℤ) :
    ∃ m : ℤ, (2 + 9 * s) ^ (2 * (3 ^ v * q)) - (2 + 9 * s') ^ (2 * (3 ^ v * q)) =
      3 ^ (v + 2) * (s - s') * m ∧ (3 : ℤ) ∣ m - q := by
  have hx : (3 : ℤ) ∣ (2 + 9 * s) ^ 2 - 1 := ⟨1 + 12 * s + 27 * s ^ 2, by ring⟩
  have hy : (3 : ℤ) ∣ (2 + 9 * s') ^ 2 - 1 := ⟨1 + 12 * s' + 27 * s' ^ 2, by ring⟩
  obtain ⟨m, hm, hm3⟩ := lte_three_mod hx hy v q
  refine ⟨(4 + 9 * (s + s')) * m, ?_, ?_⟩
  · rw [pow_mul (2 + 9 * s), pow_mul (2 + 9 * s'), hm]; ring
  · obtain ⟨c, hc⟩ := hm3
    exact ⟨(1 + 3 * (s + s')) * m + c, by linear_combination hc⟩

/-! ### The transversal class of the tied level -/

/-- The residue deciding the tied level: `κ = (−1)^{S_p + a}(a − a') − q`. -/
def tieKappa (S a a' q : ℕ) : ℤ := (-1) ^ (S + a) * ((a : ℤ) - a') - q

/-- **Transversality of the `κ ≢ 0` class at the tied level.**  At level `L = v − 1` with
`a ≡ a' mod 2` and `3 ∤ κ`: `F(s) − F(s') = 3^{L+3}(s − s')·m`, `3 ∤ m`. -/
theorem disk_pair_sub_of_kappa {q L : ℕ} (hq : ¬ 3 ∣ q) (p t t' : List ℕ) (hp : p.length = L)
    {a a' : ℕ} (hpar : a % 2 = a' % 2) (hκ : ¬ (3 : ℤ) ∣ tieKappa (letterSum p) a a' q)
    (s s' : ℤ) :
    ∃ m : ℤ, (wordVal (2 + 9 * s) (p ++ a :: t) -
        (2 + 9 * s) ^ (2 * (3 ^ (L + 1) * q)) * wordVal (2 + 9 * s) (p ++ a' :: t')) -
      (wordVal (2 + 9 * s') (p ++ a :: t) -
        (2 + 9 * s') ^ (2 * (3 ^ (L + 1) * q)) * wordVal (2 + 9 * s') (p ++ a' :: t')) =
      3 ^ (L + 3) * (s - s') * m ∧ ¬ (3 : ℤ) ∣ m := by
  rw [pair_zoom, pair_zoom, tail_cons_eq, tail_cons_eq, hp]
  unfold tieKappa at hκ
  set e := 3 ^ (L + 1) * q with he
  have h2e : 2 * (e : ℤ) = 3 * (2 * 3 ^ L * q) := by rw [he]; push_cast; ring
  have hσ : ((-1 : ℤ)) ^ (2 * e + a') = (-1) ^ a := neg_one_pow_parity (by omega)
  obtain ⟨m₁, hm₁, x1, hx1⟩ := disk_gap_sub_mod (L + 1) q s s'
  obtain ⟨lam, hlam⟩ := disk_lambda_dvd (v := L + 1) hq s'
  obtain ⟨c1, hc1⟩ := disk_wordVal_sub_dvd s s' p
  obtain ⟨c2, hc2⟩ := disk_pow_sub_dvd s s' (letterSum p)
  obtain ⟨hK, hKe, x3, hx3⟩ := disk_pow_wordVal_sub s s' a t
  obtain ⟨hG, hGe, x4, hx4⟩ := disk_pow_wordVal_sub s s' (2 * e + a') t'
  rw [hσ] at hx4
  have hKb := three_dvd_disk_pow_wordVal s' (a + 1) t
  have hGb := three_dvd_disk_pow_wordVal s' (2 * e + a' + 1) t'
  obtain ⟨τ, hτ⟩ : (3 : ℤ) ∣ (2 + 9 * s') ^ (a + 1) * wordVal (2 + 9 * s') t -
      (2 + 9 * s') ^ (2 * e + a' + 1) * wordVal (2 + 9 * s') t' := by
    have := dvd_sub hKb hGb
    rwa [pow_succ (-1 : ℤ) (2 * e + a'), hσ, ← pow_succ, sub_sub_sub_cancel_right] at this
  obtain ⟨mP, hmP⟩ := wordVal_int_eq (2 + 9 * s) p
  obtain ⟨x2, hx2⟩ := three_dvd_disk_pow_sub_neg_one s' (letterSum p)
  generalize (2 + 9 * s) ^ (a + 1) * wordVal (2 + 9 * s) t = Ka at *
  generalize (2 + 9 * s') ^ (a + 1) * wordVal (2 + 9 * s') t = Kb at *
  generalize (2 + 9 * s) ^ (2 * e + a' + 1) * wordVal (2 + 9 * s) t' = Ga at *
  generalize (2 + 9 * s') ^ (2 * e + a' + 1) * wordVal (2 + 9 * s') t' = Gb at *
  generalize (2 + 9 * s) ^ (2 * e) = A at *
  generalize (2 + 9 * s') ^ (2 * e) = B at *
  generalize wordVal (2 + 9 * s) p = P at *
  generalize wordVal (2 + 9 * s') p = P' at *
  generalize (2 + 9 * s) ^ letterSum p = Sa at *
  generalize (2 + 9 * s') ^ letterSum p = Sb at *
  refine ⟨9 * lam * c1 - m₁ * P + 3 * c2 * τ + 9 * (s - s') * c2 * (hK - hG) + Sb * (hK - hG),
    ?_, ?_⟩
  · have eA : A = B + 3 ^ (L + 1 + 2) * (s - s') * m₁ := by linear_combination hm₁
    have eB : B = 1 - 3 ^ (L + 1 + 1) * lam := by linear_combination -hlam
    have eP' : P' = P - 27 * (s - s') * c1 := by linear_combination -hc1
    have eSa : Sa = Sb + 9 * (s - s') * c2 := by linear_combination hc2
    have eKa : Ka = Kb + 9 * (s - s') * hK := by linear_combination hKe
    have eGa : Ga = Gb + 9 * (s - s') * hG := by linear_combination hGe
    have eKb : Kb = Gb + 3 * τ := by linear_combination hτ
    subst eA eP' eSa eKa eGa eKb eB
    ring
  · intro h
    apply hκ
    have hres : (3 : ℤ) ∣ (9 * lam * c1 - m₁ * P + 3 * c2 * τ + 9 * (s - s') * c2 * (hK - hG) +
        Sb * (hK - hG)) - ((-1) ^ (letterSum p + a) * ((a : ℤ) - a') - q) := by
      refine ⟨3 * lam * c1 - (q * mP + x1 * P) + c2 * τ + 3 * (s - s') * c2 * (hK - hG) -
        (-1) ^ letterSum p * (-1) ^ a * (2 * 3 ^ L * q) + (-1) ^ letterSum p * (x3 - x4) +
        x2 * (hK - hG), ?_⟩
      have eP : P = 1 + 3 * mP := hmP
      have em : m₁ = q + 3 * x1 := by linear_combination hx1
      have eSb : Sb = (-1) ^ letterSum p + 3 * x2 := by linear_combination hx2
      have ehK : hK = (a + 1) * (-1) ^ a + 3 * x3 := by linear_combination hx3
      have ehG : hG = ((2 * e + a' : ℕ) + 1 : ℤ) * (-1) ^ a + 3 * x4 := by
        linear_combination hx4
      push_cast at ehG
      rw [eP, em, eSb, ehK, ehG, pow_add]
      linear_combination (-(-1 : ℤ) ^ letterSum p * (-1) ^ a) * h2e
    have := dvd_sub h hres
    rwa [sub_sub_cancel] at this

/-! ### Counting and the strata -/

/-- The `κ ≢ 0` class at the tied level has at most `3^{L+2}` disk roots. -/
theorem diskCount_le_of_kappa {q L n : ℕ} (hq : ¬ 3 ∣ q) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (hz : ZoomLevel L (3 ^ (L + 1) * q) w w')
    (hpar : letterAt w L % 2 = letterAt w' L % 2)
    (hκ : ¬ (3 : ℤ) ∣ tieKappa (letterSum (w.take L)) (letterAt w L) (letterAt w' L) q) :
    diskCount (3 ^ (L + 1) * q) n w w' ≤ 3 ^ (L + 2) := by
  obtain ⟨hL, hp, hdw, hdw'⟩ := zoomLevel_decomp hw hw' hz
  unfold diskCount
  rw [hdw, hdw']
  have := card_filter_le_of_sub (G := zoomF (L + 1) q (w.take L) (w.drop (L + 1))
    (w'.drop (L + 1)) (letterAt w L) (letterAt w' L)) (k := L + 3) (by omega)
    (fun s s' => disk_pair_sub_of_kappa hq _ _ _ hp hpar hκ s s') n
  simpa using this

/-- The tied level, `κ ≢ 0` class (transversal). -/
def ZoomKappa (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomTrans L e w w' ∧
    ¬ (3 : ℤ) ∣ tieKappa (letterSum (w.take L)) (letterAt w L) (letterAt w' L) (ordCompl[3] e)

/-- The tied level, cancel class `κ ≡ 0 mod 3`: the slope of `F` has valuation `≥ v + 3`. -/
def ZoomCancel (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomTrans L e w w' ∧
    (3 : ℤ) ∣ tieKappa (letterSum (w.take L)) (letterAt w L) (letterAt w' L) (ordCompl[3] e)

open Classical in
/-- **The transversal class of the tied level carries at most `27`.**  For every `e ≥ 1` (any
`v_3 e ≥ 1`) at the level `L = v_3 e − 1`. -/
@[blueprint (title := "Tied zoom level: the residue class kappa = (-1)^(S_p+a)(a-a') - q not divisible by 3 is transversal and carries at most 27")]
theorem diskCollOf_zoomKappa_le {e L : ℕ} (he0 : 0 < e) (hL : L + 1 = e.factorization 3)
    (n : ℕ) : diskCollOf (ZoomKappa L) e n ≤ 27 := by
  have hq : ¬ 3 ∣ ordCompl[3] e := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  have heq : e = 3 ^ (L + 1) * ordCompl[3] e := by rw [hL]; exact eq_ordProj_mul
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if ZoomKappa L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : ZoomKappa L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 2) := by
        have := diskCount_le_of_kappa hq (n := n) (by simp) (by simp)
          (heq ▸ hP.1.1) hP.1.2.1 hP.2
        rw [← heq] at this
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 3) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 3 = L + 2 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 3) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (ZoomKappa L e) e n) hs2
    _ = 3 ^ (L + 3) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 3) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 27 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

open Classical in
theorem diskCollOf_zoomTrans_le_split (L e n : ℕ) :
    diskCollOf (ZoomTrans L) e n ≤ diskCollOf (ZoomKappa L) e n + diskCollOf (ZoomCancel L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (ZoomKappa L e) e n
  have s2 := summable_stratum_term (ZoomCancel L e) e n
  rw [← Summable.tsum_add s1 s2]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (ZoomTrans L e) e n)
    (s1.add s2)
  have n1 := stratum_term_nonneg (ZoomKappa L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (ZoomCancel L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : ZoomTrans L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases hk : (3 : ℤ) ∣ tieKappa (letterSum ((List.ofFn p.1).take L))
        (letterAt (List.ofFn p.1) L) (letterAt (List.ofFn p.2) L) (ordCompl[3] e)
    · rw [if_pos (show ZoomCancel L e _ _ from ⟨hz, hk⟩)]; linarith
    · rw [if_pos (show ZoomKappa L e _ _ from ⟨hz, hk⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-- **Open node (lap 37): the cancel class of the tied level.**  Level `L = v_3 e − 1` (`9 ∣ e`),
even first disagreement with `3 ∤ a' − a` and `κ = (−1)^{S_p + a}(a − a') − q ≡ 0 mod 3`: the
leading slope term cancels, `3^{v+3} ∣ F(s) − F(s')`.  This is the `v = 1` problem's cancel class
shifted by `v − 1` (relative Newton height `rel_newton_height`); `Cubic7` at `v = 1` lives in the
unshifted cancel class.  Weak form `O(3^{v_3 e})`.  Probe (`zoom3.py`, `n = 8`, 64k pairs):
`1.70, 1.74, 1.55, 1.47` for `e = 9, 18, 27, 81` (`1.86, 1.50` at `e = 3, 6`, the `v = 1`
level `L = 0`). -/
def ZoomCancelBounded : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 9 ∣ e → 0 < e →
    diskCollOf (ZoomCancel (e.factorization 3 - 1)) e n ≤ C * 3 ^ e.factorization 3

/-- **Edge (lap 37): the tied level rests on its cancel class.** -/
@[blueprint (title := "Tied zoom level: ZoomTiedBounded follows from the bound on its cancel class (the other residue class is transversal)")]
theorem zoomTiedBounded_of_cancel (h : ZoomCancelBounded) : ZoomTiedBounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨27 + |C|, fun e n h9 he0 => ?_⟩
  have hv : 1 ≤ e.factorization 3 := by
    have : 3 ∣ e := dvd_trans ⟨3, rfl⟩ h9
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three he0.ne').1 this
  have h3 : (1 : ℝ) ≤ 3 ^ e.factorization 3 := one_le_pow₀ (by norm_num)
  have h1 := diskCollOf_zoomTrans_le_split (e.factorization 3 - 1) e n
  have h2 := diskCollOf_zoomKappa_le he0 (by omega : e.factorization 3 - 1 + 1 = _) n
  have h4 := (hC e n h9 he0).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hC0 := abs_nonneg C
  nlinarith

/-- **Corollary (lap 37): objective B from `Cubic7Bounded`, the cancel class of the tied level
and the sub-recursion.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, the tied-level cancel-class bound and the sub-recursion bound")]
theorem diskMeanBounded_of_cubic7_cancel_rec (hc : Cubic7Bounded) (ht : ZoomCancelBounded)
    (hr : ZoomRecBounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_tied_rec hc (zoomTiedBounded_of_cancel ht) hr

end NormalNumbers.CollatzMirror.Sibling
