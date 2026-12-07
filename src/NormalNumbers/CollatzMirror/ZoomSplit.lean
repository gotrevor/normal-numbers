/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomLevel

/-!
# The zoom levels split by the first disagreement (lane G, lap 36)

At zoom level `L` the pair is `(p ++ a :: t, p ++ a' :: t')` with `|p| = L` and `a ≠ a'`.  With
`B = 2e + a'`, `H = r^{a+1} W_t − r^{B+1} W_{t'}`, the zoom identity reads
`F = Λ U_p + 3^L r^{S_p}(Λ + 3H)`.  On the disk, `H ≡ (−1)^{a+1} − (−1)^{B+1} mod 3`, and
`H(s) − H(s') = 9(s − s')·h` with `h ≡ (a+1)(−1)^a − (B+1)(−1)^B mod 3`.  Hence, below `v = v_3 e`:

* **odd** `a − a'`: `v_3 F = L + 1`, so no disk roots (`diskCount_eq_zero_of_odd`);
* **even**, `3 ∤ a' − a`, `L ≤ v − 2`: `F(s) − F(s') = 3^{L+3}(s − s')·unit`, at most `3^{L+2}`
  roots (`diskCount_le_of_trans`), so the stratum carries at most `27` (`diskCollOf_zoomTrans_le`);
* what is left: the **tied level** `L = v − 1` (even, `3 ∤ a' − a`; node `ZoomTiedBounded`) and the
  **sub-recursion** `6 ∣ a' − a` (node `ZoomRecBounded`).  Edge:
  `zoomLevelBoundedExp_of_tied_rec`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Disk differences of `r^{k+1} W_t` -/

/-- `X^{k+1} − Y^{k+1} = (X − Y)·M` with `M ≡ (k+1) Y^k mod 3`, for `X ≡ Y mod 3`. -/
theorem pow_succ_sub_geom {X Y : ℤ} (hXY : (3 : ℤ) ∣ X - Y) :
    ∀ k : ℕ, ∃ M : ℤ, X ^ (k + 1) - Y ^ (k + 1) = (X - Y) * M ∧
      (3 : ℤ) ∣ M - (k + 1) * Y ^ k
  | 0 => ⟨1, by ring, by simp⟩
  | k + 1 => by
      obtain ⟨M, hM, hM3⟩ := pow_succ_sub_geom hXY k
      refine ⟨X * M + Y ^ (k + 1), by linear_combination X * hM, ?_⟩
      have e : X * M + Y ^ (k + 1) - ((k + 1 : ℕ) + 1 : ℤ) * Y ^ (k + 1) =
          X * (M - (k + 1) * Y ^ k) + (k + 1) * Y ^ k * (X - Y) := by push_cast; ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right hM3 _) (dvd_mul_of_dvd_right hXY _)

theorem three_dvd_disk_pow_sub_neg_one (s : ℤ) (k : ℕ) :
    (3 : ℤ) ∣ (2 + 9 * s) ^ k - (-1) ^ k := by
  have := sub_dvd_pow_sub_pow (2 + 9 * s) (-1) k
  exact dvd_trans ⟨1 + 3 * s, by ring⟩ this

/-- `r^k W_t(r) ≡ (−1)^k mod 3` on the disk. -/
theorem three_dvd_disk_pow_wordVal (s : ℤ) (k : ℕ) (t : List ℕ) :
    (3 : ℤ) ∣ (2 + 9 * s) ^ k * wordVal (2 + 9 * s) t - (-1) ^ k := by
  obtain ⟨m, hm⟩ := wordVal_int_eq (2 + 9 * s) t
  obtain ⟨c, hc⟩ := three_dvd_disk_pow_sub_neg_one s k
  rw [hm]
  exact ⟨(2 + 9 * s) ^ k * m + c, by linear_combination hc⟩

/-- `r^{k+1} W_t(r) − r'^{k+1} W_t(r') = 9(s − s')·h` with `h ≡ (k+1)(−1)^k mod 3`. -/
theorem disk_pow_wordVal_sub (s s' : ℤ) (k : ℕ) (t : List ℕ) :
    ∃ h : ℤ, (2 + 9 * s) ^ (k + 1) * wordVal (2 + 9 * s) t -
        (2 + 9 * s') ^ (k + 1) * wordVal (2 + 9 * s') t = 9 * (s - s') * h ∧
      (3 : ℤ) ∣ h - (k + 1) * (-1) ^ k := by
  obtain ⟨x, hx⟩ := disk_wordVal_sub_dvd s s' t
  obtain ⟨M, hM, hM3⟩ := pow_succ_sub_geom (X := 2 + 9 * s) (Y := 2 + 9 * s')
    ⟨3 * (s - s'), by ring⟩ k
  obtain ⟨mW, hW⟩ := wordVal_int_eq (2 + 9 * s') t
  obtain ⟨c, hc⟩ := three_dvd_disk_pow_sub_neg_one s' k
  obtain ⟨d, hd⟩ := hM3
  refine ⟨3 * (2 + 9 * s) ^ (k + 1) * x + wordVal (2 + 9 * s') t * M, ?_, ?_⟩
  · rw [show (2 + 9 * s) - (2 + 9 * s') = 9 * (s - s') by ring] at hM
    linear_combination (2 + 9 * s) ^ (k + 1) * hx + wordVal (2 + 9 * s') t * hM
  · rw [hW]
    exact ⟨(2 + 9 * s) ^ (k + 1) * x + mW * M + d + (k + 1) * c, by
      linear_combination hd + (k + 1 : ℤ) * hc⟩

theorem not_three_dvd_disk_pow (s : ℤ) (k : ℕ) : ¬ (3 : ℤ) ∣ (2 + 9 * s) ^ k := by
  intro h
  have := Int.prime_three.dvd_of_dvd_pow h
  omega

/-- The tail of a level-`L` pair: `F_e(a :: t, a' :: t') = Λ + 3H`. -/
theorem tail_cons_eq {R : Type*} [CommRing R] (r : R) (e a a' : ℕ) (t t' : List ℕ) :
    wordVal r (a :: t) - r ^ (2 * e) * wordVal r (a' :: t') =
      (1 - r ^ (2 * e)) + 3 * (r ^ (a + 1) * wordVal r t -
        r ^ (2 * e + a' + 1) * wordVal r t') := by
  simp only [wordVal]; ring

theorem neg_one_pow_parity {a b : ℕ} (h : a % 2 = b % 2) : ((-1 : ℤ)) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-! ### The transversal levels -/

/-- **Transversality below the tie.**  At level `L ≤ v − 2` with `a ≡ a' mod 2` and `3 ∤ a' − a`:
`F(s) − F(s') = 3^{L+3}(s − s')·m`, `3 ∤ m`. -/
theorem disk_pair_sub_of_trans {v q L : ℕ} (hq : ¬ 3 ∣ q) (hLv : L + 2 ≤ v) (p t t' : List ℕ)
    (hp : p.length = L) {a a' : ℕ} (hpar : a % 2 = a' % 2) (h3 : ¬ (3 : ℤ) ∣ (a' : ℤ) - a)
    (s s' : ℤ) :
    ∃ m : ℤ, (wordVal (2 + 9 * s) (p ++ a :: t) -
        (2 + 9 * s) ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s) (p ++ a' :: t')) -
      (wordVal (2 + 9 * s') (p ++ a :: t) -
        (2 + 9 * s') ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s') (p ++ a' :: t')) =
      3 ^ (L + 3) * (s - s') * m ∧ ¬ (3 : ℤ) ∣ m := by
  obtain ⟨j, rfl⟩ : ∃ j, v = L + 2 + j := ⟨v - L - 2, by omega⟩
  rw [pair_zoom, pair_zoom, tail_cons_eq, tail_cons_eq, hp]
  set e := 3 ^ (L + 2 + j) * q with he
  have h3e : (3 : ℤ) ∣ 2 * (e : ℤ) := ⟨2 * 3 ^ (L + 1 + j) * q, by
    rw [he]; push_cast; ring⟩
  have hσ : ((-1 : ℤ)) ^ (2 * e + a') = (-1) ^ a := neg_one_pow_parity (by omega)
  obtain ⟨m₁, hm₁, -⟩ := disk_gap_sub (v := L + 2 + j) hq s s'
  obtain ⟨lam, hlam⟩ := disk_lambda_dvd (v := L + 2 + j) hq s'
  obtain ⟨c1, hc1⟩ := disk_wordVal_sub_dvd s s' p
  obtain ⟨c2, hc2⟩ := disk_pow_sub_dvd s s' (letterSum p)
  obtain ⟨hK, hKe, hK3⟩ := disk_pow_wordVal_sub s s' a t
  obtain ⟨hG, hGe, hG3⟩ := disk_pow_wordVal_sub s s' (2 * e + a') t'
  have hKb := three_dvd_disk_pow_wordVal s' (a + 1) t
  have hGb := three_dvd_disk_pow_wordVal s' (2 * e + a' + 1) t'
  obtain ⟨τ, hτ⟩ : (3 : ℤ) ∣ (2 + 9 * s') ^ (a + 1) * wordVal (2 + 9 * s') t -
      (2 + 9 * s') ^ (2 * e + a' + 1) * wordVal (2 + 9 * s') t' := by
    have := dvd_sub hKb hGb
    rwa [pow_succ (-1 : ℤ) (2 * e + a'), hσ, ← pow_succ, sub_sub_sub_cancel_right] at this
  have hSa := not_three_dvd_disk_pow s (letterSum p)
  -- the unit part
  have hunit : ¬ (3 : ℤ) ∣ (2 + 9 * s) ^ letterSum p * (hK - hG) := by
    intro h
    rcases Int.prime_three.dvd_mul.1 h with h | h
    · exact hSa h
    · have h' : (3 : ℤ) ∣ (-1) ^ a * ((a : ℤ) - 2 * e - a') := by
        have := dvd_add (dvd_sub h hK3) hG3
        have e2 : hK - hG - (hK - (↑a + 1) * (-1) ^ a) + (hG - (↑(2 * e + a') + 1) * (-1) ^ (2 * e + a')) =
            (-1) ^ a * ((a : ℤ) - 2 * e - a') := by
          rw [hσ]; push_cast; ring
        rwa [e2] at this
      rcases Int.prime_three.dvd_mul.1 h' with h'' | h''
      · have := Int.prime_three.dvd_of_dvd_pow h''; omega
      · apply h3
        have := dvd_add h'' h3e
        have e3 : (a : ℤ) - 2 * e - a' + 2 * e = -((a' : ℤ) - a) := by ring
        rw [e3, dvd_neg] at this
        exact this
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
  refine ⟨Sa * (hK - hG) + 3 * (τ * c2 + 3 ^ j * (-m₁ * (P - 3 ^ L * Sa) +
    3 * lam * (3 * c1 - 3 ^ L * c2)) + 3 ^ (L + j) * (-Sa * m₁ + 3 * lam * c2)), ?_, ?_⟩
  · have eA : A = B + 3 ^ (L + 2 + j + 2) * (s - s') * m₁ := by linear_combination hm₁
    have eB : B = 1 - 3 ^ (L + 2 + j + 1) * lam := by linear_combination -hlam
    have eP' : P' = P - 27 * (s - s') * c1 := by linear_combination -hc1
    have eSa : Sa = Sb + 9 * (s - s') * c2 := by linear_combination hc2
    have eKa : Ka = Kb + 9 * (s - s') * hK := by linear_combination hKe
    have eGa : Ga = Gb + 9 * (s - s') * hG := by linear_combination hGe
    have eKb : Kb = Gb + 3 * τ := by linear_combination hτ
    subst eA eP' eSa eKa eGa eKb eB
    ring
  · intro h
    exact hunit ((dvd_add_left (dvd_mul_right 3 _)).1 h)

/-! ### The odd levels -/

/-- **Odd first disagreement.**  At level `L ≤ v − 1` with `a ≢ a' mod 2`, `v_3 F(s) = L + 1`. -/
theorem not_dvd_pair_of_odd {v q L : ℕ} (hq : ¬ 3 ∣ q) (hLv : L + 1 ≤ v) (p t t' : List ℕ)
    (hp : p.length = L) {a a' : ℕ} (hpar : a % 2 ≠ a' % 2) (s : ℤ) :
    ¬ (3 : ℤ) ^ (L + 2) ∣ wordVal (2 + 9 * s) (p ++ a :: t) -
        (2 + 9 * s) ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s) (p ++ a' :: t') := by
  obtain ⟨j, rfl⟩ : ∃ j, v = L + 1 + j := ⟨v - L - 1, by omega⟩
  rw [pair_zoom, tail_cons_eq, hp]
  set e := 3 ^ (L + 1 + j) * q with he
  have hσ : ((-1 : ℤ)) ^ (2 * e + a' + 1) = (-1) ^ a := neg_one_pow_parity (by omega)
  obtain ⟨lam, hlam⟩ := disk_lambda_dvd (v := L + 1 + j) hq s
  have hKa := three_dvd_disk_pow_wordVal s (a + 1) t
  have hGa := three_dvd_disk_pow_wordVal s (2 * e + a' + 1) t'
  have hSa := not_three_dvd_disk_pow s (letterSum p)
  have hH : ¬ (3 : ℤ) ∣ (2 + 9 * s) ^ letterSum p * ((2 + 9 * s) ^ (a + 1) *
      wordVal (2 + 9 * s) t - (2 + 9 * s) ^ (2 * e + a' + 1) * wordVal (2 + 9 * s) t') := by
    intro h
    rcases Int.prime_three.dvd_mul.1 h with h | h
    · exact hSa h
    · have := dvd_add (dvd_sub h hKa) hGa
      rw [hσ] at this
      have e2 : (2 + 9 * s) ^ (a + 1) * wordVal (2 + 9 * s) t -
          (2 + 9 * s) ^ (2 * e + a' + 1) * wordVal (2 + 9 * s) t' -
          ((2 + 9 * s) ^ (a + 1) * wordVal (2 + 9 * s) t - (-1) ^ (a + 1)) +
          ((2 + 9 * s) ^ (2 * e + a' + 1) * wordVal (2 + 9 * s) t' - (-1) ^ a) =
          -2 * (-1) ^ a := by ring
      rw [e2] at this
      rcases neg_one_pow_eq_or ℤ a with h1 | h1 <;> rw [h1] at this <;> omega
  intro h
  apply hH
  have e1 : (1 - (2 + 9 * s) ^ (2 * e)) * (wordVal (2 + 9 * s) p - 3 ^ L * (2 + 9 * s) ^ letterSum p) +
      3 ^ L * (2 + 9 * s) ^ letterSum p * ((1 - (2 + 9 * s) ^ (2 * e)) + 3 * ((2 + 9 * s) ^ (a + 1) *
        wordVal (2 + 9 * s) t - (2 + 9 * s) ^ (2 * e + a' + 1) * wordVal (2 + 9 * s) t')) =
      3 ^ (L + 1) * (3 * (3 ^ j * lam * (wordVal (2 + 9 * s) p - 3 ^ L * (2 + 9 * s) ^ letterSum p) +
        3 ^ (L + j) * (2 + 9 * s) ^ letterSum p * lam) + (2 + 9 * s) ^ letterSum p *
        ((2 + 9 * s) ^ (a + 1) * wordVal (2 + 9 * s) t - (2 + 9 * s) ^ (2 * e + a' + 1) *
          wordVal (2 + 9 * s) t')) := by
    rw [hlam]; ring
  rw [e1, show (3 : ℤ) ^ (L + 2) = 3 ^ (L + 1) * 3 by ring] at h
  have := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (L + 1) ≠ 0)).1 h
  exact (dvd_add_right (dvd_mul_right 3 _)).1 this

/-! ### Counting -/

/-- A uniformly transversal disk function has at most `3^{k−1}` roots mod `3^{n+1}` among `s < 3^n`. -/
theorem card_filter_le_of_sub {G : ℤ → ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hdiff : ∀ s s' : ℤ, ∃ m : ℤ, G s - G s' = 3 ^ k * (s - s') * m ∧ ¬ (3 : ℤ) ∣ m) (n : ℕ) :
    ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣ G s)).card ≤ 3 ^ (k - 1) := by
  rcases le_or_gt (n + 1) k with hn | hn
  · exact (card_filter_le _ _).trans ((card_range _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hc := card_le_of_modEq_pow (S := (range (3 ^ n)).filter
      (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣ G s)) (M := n) (j := n + 1 - k) (filter_subset _ _) (by
    intro s hs s' hs'
    obtain ⟨m, hm, hm3⟩ := hdiff s s'
    have hD : (3 : ℤ) ^ k * 3 ^ (n + 1 - k) ∣ 3 ^ k * ((s - s') * m) := by
      rw [← pow_add, show k + (n + 1 - k) = n + 1 by omega, ← mul_assoc, ← hm]
      exact dvd_sub (mem_filter.1 hs).2 (mem_filter.1 hs').2
    have hD2 := (mul_dvd_mul_iff_left (by positivity)).1 hD
    have hcop : IsCoprime ((3 : ℤ) ^ (n + 1 - k)) m :=
      ((Int.prime_three.coprime_iff_not_dvd).2 hm3).pow_left
    have hd := hcop.dvd_of_dvd_mul_right hD2
    have : s' ≡ s [MOD 3 ^ (n + 1 - k)] := by rw [Nat.modEq_iff_dvd]; push_cast; exact hd
    exact this.symm)
  calc _ ≤ 3 ^ (n - (n + 1 - k)) := hc
    _ = 3 ^ (k - 1) := by congr 1; omega

/-- The letter at position `L` (`0` beyond the end). -/
def letterAt (w : List ℕ) (L : ℕ) : ℕ := (w[L]?).getD 0

/-- A level-`L` pair of `n`-letter words decomposes as `(p ++ a :: t, p ++ a' :: t')`. -/
theorem zoomLevel_decomp {L e n : ℕ} {w w' : List ℕ} (hw : w.length = n) (hw' : w'.length = n)
    (hz : ZoomLevel L e w w') :
    L < n ∧ (w.take L).length = L ∧ w = w.take L ++ letterAt w L :: w.drop (L + 1) ∧
      w' = w.take L ++ letterAt w' L :: w'.drop (L + 1) := by
  have hL : L < n := by
    by_contra h
    apply hz.2
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have h1 := hz.1
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h1
  have dec : ∀ u : List ℕ, L < u.length → u = u.take L ++ letterAt u L :: u.drop (L + 1) := by
    intro u hu
    unfold letterAt
    rw [List.getElem?_eq_getElem hu, Option.getD_some, ← List.drop_eq_getElem_cons hu,
      List.take_append_drop]
  refine ⟨hL, by simp; omega, dec w (by omega), ?_⟩
  rw [hz.1]; exact dec w' (by omega)

/-- `F_e(p ++ a :: t, p ++ a' :: t')`, `e = 3^v q`, on the disk. -/
abbrev zoomF (v q : ℕ) (p t t' : List ℕ) (a a' : ℕ) (s : ℤ) : ℤ :=
  wordVal (2 + 9 * s) (p ++ a :: t) -
    (2 + 9 * s) ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s) (p ++ a' :: t')

/-- Odd first disagreement below `v`: no disk roots. -/
theorem diskCount_eq_zero_of_odd {v q L n : ℕ} (hq : ¬ 3 ∣ q) (hLv : L + 1 ≤ v) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (hz : ZoomLevel L (3 ^ v * q) w w')
    (hpar : letterAt w L % 2 ≠ letterAt w' L % 2) : diskCount (3 ^ v * q) n w w' = 0 := by
  obtain ⟨hL, hp, hdw, hdw'⟩ := zoomLevel_decomp hw hw' hz
  unfold diskCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s _ h
  rw [hdw, hdw'] at h
  exact not_dvd_pair_of_odd hq hLv _ _ _ hp hpar (s : ℤ)
    (dvd_trans (pow_dvd_pow 3 (by omega)) h)

/-- Even first disagreement with `3 ∤ a' − a`, at `L ≤ v − 2`: at most `3^{L+2}` disk roots. -/
theorem diskCount_le_of_trans {v q L n : ℕ} (hq : ¬ 3 ∣ q) (hLv : L + 2 ≤ v) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (hz : ZoomLevel L (3 ^ v * q) w w')
    (hpar : letterAt w L % 2 = letterAt w' L % 2) (h3 : letterAt w L % 3 ≠ letterAt w' L % 3) :
    diskCount (3 ^ v * q) n w w' ≤ 3 ^ (L + 2) := by
  obtain ⟨hL, hp, hdw, hdw'⟩ := zoomLevel_decomp hw hw' hz
  have h3' : ¬ (3 : ℤ) ∣ (letterAt w' L : ℤ) - letterAt w L := by omega
  unfold diskCount
  rw [hdw, hdw']
  have := card_filter_le_of_sub (G := zoomF v q (w.take L) (w.drop (L + 1)) (w'.drop (L + 1))
    (letterAt w L) (letterAt w' L)) (k := L + 3) (by omega)
    (fun s s' => disk_pair_sub_of_trans hq hLv _ _ _ hp hpar h3' s s') n
  simpa using this

/-! ### The stratum sums -/

/-- Level `L`, odd first disagreement. -/
def ZoomOdd (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomLevel L e w w' ∧ letterAt w L % 2 ≠ letterAt w' L % 2

/-- Level `L`, even first disagreement with `3 ∤ a' − a` (transversal below `v − 1`, tied at
`v − 1`). -/
def ZoomTrans (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomLevel L e w w' ∧ letterAt w L % 2 = letterAt w' L % 2 ∧ letterAt w L % 3 ≠ letterAt w' L % 3

/-- Level `L`, `6 ∣ a' − a` (the sub-recursion). -/
def ZoomRec (L e : ℕ) (w w' : List ℕ) : Prop :=
  ZoomLevel L e w w' ∧ letterAt w L % 2 = letterAt w' L % 2 ∧ letterAt w L % 3 = letterAt w' L % 3

theorem eq_ordProj_mul {e : ℕ} : e = 3 ^ e.factorization 3 * ordCompl[3] e :=
  (Nat.ordProj_mul_ordCompl_eq_self e 3).symm

open Classical in
theorem diskCollOf_zoomOdd_eq_zero {e L : ℕ} (he0 : 0 < e) (hL : L + 1 ≤ e.factorization 3)
    (n : ℕ) : diskCollOf (ZoomOdd L) e n = 0 := by
  have hq : ¬ 3 ∣ ordCompl[3] e := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  unfold diskCollOf
  refine (tsum_congr fun p => ?_).trans tsum_zero
  by_cases h : ZoomOdd L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos h]
    have h0 := diskCount_eq_zero_of_odd hq hL (n := n) (by simp) (by simp)
      (eq_ordProj_mul (e := e) ▸ h.1) h.2
    rw [← eq_ordProj_mul] at h0
    rw [h0]; simp
  · rw [if_neg h, mul_zero]

open Classical in
/-- **The transversal zoom levels carry at most `27` each.** -/
@[blueprint (title := "Zoom: at a level L <= v_3(e) - 2 the pairs whose first disagreement is even with 3 not dividing a' - a are transversal and carry at most 27")]
theorem diskCollOf_zoomTrans_le {e L : ℕ} (he0 : 0 < e) (hL : L + 2 ≤ e.factorization 3)
    (n : ℕ) : diskCollOf (ZoomTrans L) e n ≤ 27 := by
  have hq : ¬ 3 ∣ ordCompl[3] e := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1).1; omega), mul_zero], tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if ZoomTrans L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 3) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : ZoomTrans L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 2) := by
        have := diskCount_le_of_trans hq hL (n := n) (by simp) (by simp)
          (eq_ordProj_mul (e := e) ▸ hP.1) hP.2.1 hP.2.2
        rw [← eq_ordProj_mul] at this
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
        Summable.tsum_le_tsum hterm (summable_stratum_term (ZoomTrans L e) e n) hs2
    _ = 3 ^ (L + 3) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 3) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 27 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

/-! ### What is left: the tied level and the sub-recursion -/

open Classical in
theorem diskCollOf_zoomLevel_le_split (L e n : ℕ) :
    diskCollOf (ZoomLevel L) e n ≤
      diskCollOf (ZoomOdd L) e n + diskCollOf (ZoomTrans L) e n + diskCollOf (ZoomRec L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (ZoomOdd L e) e n
  have s2 := summable_stratum_term (ZoomTrans L e) e n
  have s3 := summable_stratum_term (ZoomRec L e) e n
  rw [← Summable.tsum_add s1 s2, ← Summable.tsum_add (s1.add s2) s3]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (ZoomLevel L e) e n)
    ((s1.add s2).add s3)
  have n1 := stratum_term_nonneg (ZoomOdd L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (ZoomTrans L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n3 := stratum_term_nonneg (ZoomRec L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : ZoomLevel L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases h2 : letterAt (List.ofFn p.1) L % 2 = letterAt (List.ofFn p.2) L % 2
    · by_cases h3 : letterAt (List.ofFn p.1) L % 3 = letterAt (List.ofFn p.2) L % 3
      · rw [if_pos (show ZoomRec L e _ _ from ⟨hz, h2, h3⟩)]; linarith
      · rw [if_pos (show ZoomTrans L e _ _ from ⟨hz, h2, h3⟩)]; linarith
    · rw [if_pos (show ZoomOdd L e _ _ from ⟨hz, h2⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-- **Open node (lap 36): the tied level.**  Level `L = v_3 e − 1` (`9 ∣ e`), even first
disagreement with `3 ∤ a' − a`: the slopes of the target `Λ U_p/3^{L+1}` and of `H` are both
exactly `2` and can cancel; after dividing by `3^v` this is a shifted copy of the `v_3 e = 1`
problem (relative Newton height 3).  Weak form: carries `O(3^{v_3 e})`.  Probe (`zoom2.py`,
`n = 9`, 160k pairs): `2.21, 2.25, 1.86` for `e = 9, 27, 81`. -/
def ZoomTiedBounded : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 9 ∣ e → 0 < e →
    diskCollOf (ZoomTrans (e.factorization 3 - 1)) e n ≤ C * 3 ^ e.factorization 3

/-- **Open node (lap 36): the sub-recursion.**  Level `L < v_3 e` (`9 ∣ e`), `6 ∣ a' − a`: the
tail is `T + r^{a+1} F_{e₁}(t, t')` with `e₁ = e + (a' − a)/2`, `3 ∣ e₁`, a zoom problem again with
a target of valuation `v − L`.  Weak form: carries `O(3^L)`.  Probe (`zoom2.py`): `0.06–0.20` per
level, flat in `v` (`e = 9, 27, 81`). -/
def ZoomRecBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L < e.factorization 3 → diskCollOf (ZoomRec L) e n ≤ C * 3 ^ L

/-- **Edge (lap 36): the zoom levels rest on the tied level and the sub-recursion.**  Odd first
disagreements carry nothing below `v`, the transversal ones at most `27` per level. -/
@[blueprint (title := "Objective B: the weak zoom-level bound follows from the tied-level and sub-recursion bounds (odd and transversal first disagreements are bounded unconditionally)")]
theorem zoomLevelBoundedExp_of_tied_rec (ht : ZoomTiedBounded) (hr : ZoomRecBounded) :
    ZoomLevelBoundedExp := by
  obtain ⟨A, hA⟩ := ht
  obtain ⟨B, hB⟩ := hr
  refine ⟨27 + 3 * |A| + |B|, fun e n L h9 hL => ?_⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at hL
    · exact h
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have hA0 := abs_nonneg A
  have hB0 := abs_nonneg B
  have hsplit := diskCollOf_zoomLevel_le_split L e n
  have hodd := diskCollOf_zoomOdd_eq_zero he0 (by omega : L + 1 ≤ e.factorization 3) n
  have hrec := (hB e n L h9 hL).trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  have htr : diskCollOf (ZoomTrans L) e n ≤ 27 * 3 ^ L + 3 * |A| * 3 ^ L := by
    rcases Nat.lt_or_ge (L + 1) (e.factorization 3) with h | h
    · have := diskCollOf_zoomTrans_le he0 (by omega : L + 2 ≤ e.factorization 3) n
      nlinarith
    · obtain rfl : L = e.factorization 3 - 1 := by omega
      have := (hA e n h9 he0).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
      have e3 : (3 : ℝ) ^ e.factorization 3 = 3 * 3 ^ (e.factorization 3 - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e3] at this
      nlinarith
  nlinarith

/-- **Corollary (lap 36): objective B from `Cubic7Bounded`, the tied level and the
sub-recursion.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded, the tied-level bound and the sub-recursion bound")]
theorem diskMeanBounded_of_cubic7_tied_rec (hc : Cubic7Bounded) (ht : ZoomTiedBounded)
    (hr : ZoomRecBounded) : DiskMeanBounded :=
  diskMeanBounded_of_cubic7_zoomLevelExp hc (zoomLevelBoundedExp_of_tied_rec ht hr)

end NormalNumbers.CollatzMirror.Sibling
