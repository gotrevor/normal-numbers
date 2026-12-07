/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.GapPos

/-!
# The zoom: common-prefix levels of a degenerate gap (lane G, lap 36)

For a word pair `(p ++ t, p ++ t')` with common prefix `p` of length `L`, `wordVal_append` gives the
**zoom identity**

`F_e(p ++ t, p ++ t') = Λ_e·(W_p − 3^L r^{S_p}) + 3^L r^{S_p} F_e(t, t')`,  `Λ_e = 1 − r^{2e}`.

On the disk `r = 2 + 9s`, with `e = 3^v q`, `3 ∤ q`, LTE gives
`r^{2e} − r'^{2e} = 3^{v+2}(s − s')·unit` and `3^{v+1} ∣ Λ_e`.  So when the common prefix has length
`≥ v ≥ 1` the pair polynomial is uniformly transversal: `F(s) − F(s') = 3^{v+2}(s − s')·unit`
(`pairPoly_sub_of_prefix`), whence at most `3^{v+1}` disk roots (`diskCount_le_of_prefix`).  The
prefix event has weight `3^{-v}` (`prefixMass_le` with the agreement step, weight `1/3`), so the
pairs with common prefix `≥ v_3 e` carry at most `9` (`diskCollOf_prefixGe_le`).

What is left are the zoom levels `L < v_3 e` (`ZoomLevel L`).  Open node `ZoomLevelBounded`
(each level carries `O(1)`, probe `zoom.py`), its weak form `ZoomLevelBoundedExp` (level `L`
carries `O(3^L)`), and the edge `deep8BoundedPos_of_zoomLevelExp`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Lifting the exponent at `p = 3` -/

theorem three_dvd_pow_sub_one {x : ℤ} (hx : (3 : ℤ) ∣ x - 1) (k : ℕ) : (3 : ℤ) ∣ x ^ k - 1 := by
  have := sub_dvd_pow_sub_pow x 1 k
  rw [one_pow] at this
  exact dvd_trans hx this

/-- `x^{3^v} − y^{3^v} = (x − y)·3^v·m` with `3 ∤ m`, for `x ≡ y ≡ 1 mod 3`. -/
theorem lte_three_pow {x y : ℤ} (hx : (3 : ℤ) ∣ x - 1) (hy : (3 : ℤ) ∣ y - 1) :
    ∀ v : ℕ, ∃ m : ℤ, x ^ 3 ^ v - y ^ 3 ^ v = (x - y) * 3 ^ v * m ∧ ¬ (3 : ℤ) ∣ m
  | 0 => ⟨1, by simp, by norm_num⟩
  | v + 1 => by
      obtain ⟨m, hm, hm3⟩ := lte_three_pow hx hy v
      obtain ⟨d, hd⟩ : (3 : ℤ) ∣ x - y := by
        have := dvd_sub hx hy; rwa [sub_sub_sub_cancel_right] at this
      set X := x ^ 3 ^ v
      set Y := y ^ 3 ^ v
      have hX := three_dvd_pow_sub_one hx (3 ^ v)
      have hY := three_dvd_pow_sub_one hy (3 ^ v)
      obtain ⟨a, ha⟩ := hX
      obtain ⟨b, hb⟩ := hY
      refine ⟨m * (X * Y + 3 * d ^ 2 * 9 ^ v * m ^ 2), ?_, ?_⟩
      · have e1 : x ^ 3 ^ (v + 1) = X ^ 3 := by rw [pow_succ, pow_mul]
        have e2 : y ^ 3 ^ (v + 1) = Y ^ 3 := by rw [pow_succ, pow_mul]
        rw [e1, e2]
        have : X ^ 3 - Y ^ 3 = (X - Y) * ((X - Y) ^ 2 + 3 * X * Y) := by ring
        rw [this, hm, hd]
        have h9 : (9 : ℤ) ^ v = 3 ^ v * 3 ^ v := by rw [← mul_pow]; norm_num
        rw [h9]; ring
      · intro h
        rcases Int.prime_three.dvd_mul.1 h with h | h
        · exact hm3 h
        · have hXY : (3 : ℤ) ∣ X * Y := (dvd_add_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _)).1 h
          rcases Int.prime_three.dvd_mul.1 hXY with h' | h'
          · have : (3 : ℤ) ∣ X - (X - 1) := dvd_sub h' ⟨a, ha⟩
            norm_num at this
          · have : (3 : ℤ) ∣ Y - (Y - 1) := dvd_sub h' ⟨b, hb⟩
            norm_num at this

/-- `X^q − Y^q = (X − Y)·M` with `M ≡ q mod 3`, for `X ≡ Y ≡ 1 mod 3`. -/
theorem pow_sub_pow_geom_three {X Y : ℤ} (hX : (3 : ℤ) ∣ X - 1) (hY : (3 : ℤ) ∣ Y - 1) :
    ∀ q : ℕ, ∃ M : ℤ, X ^ q - Y ^ q = (X - Y) * M ∧ (3 : ℤ) ∣ M - q
  | 0 => ⟨0, by simp, by simp⟩
  | q + 1 => by
      obtain ⟨M, hM, hM3⟩ := pow_sub_pow_geom_three hX hY q
      refine ⟨X * M + Y ^ q, by rw [pow_succ, pow_succ]; linear_combination X * hM, ?_⟩
      have h1 := three_dvd_pow_sub_one hY q
      have e : X * M + Y ^ q - ((q + 1 : ℕ) : ℤ) = X * (M - q) + q * (X - 1) + (Y ^ q - 1) := by
        push_cast; ring
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hM3 _) (dvd_mul_of_dvd_right hX _)) h1

/-- **LTE at 3.**  `x^{3^v q} − y^{3^v q} = (x − y)·3^v·m` with `3 ∤ m`, for `x ≡ y ≡ 1 mod 3`
and `3 ∤ q`. -/
theorem lte_three {x y : ℤ} (hx : (3 : ℤ) ∣ x - 1) (hy : (3 : ℤ) ∣ y - 1) (v : ℕ) {q : ℕ}
    (hq : ¬ 3 ∣ q) : ∃ m : ℤ, x ^ (3 ^ v * q) - y ^ (3 ^ v * q) = (x - y) * 3 ^ v * m ∧
      ¬ (3 : ℤ) ∣ m := by
  obtain ⟨m, hm, hm3⟩ := lte_three_pow hx hy v
  obtain ⟨M, hM, hM3⟩ := pow_sub_pow_geom_three (three_dvd_pow_sub_one hx (3 ^ v))
    (three_dvd_pow_sub_one hy (3 ^ v)) q
  refine ⟨m * M, ?_, ?_⟩
  · rw [pow_mul, pow_mul, hM, hm]; ring
  · intro h
    rcases Int.prime_three.dvd_mul.1 h with h | h
    · exact hm3 h
    · have : (3 : ℤ) ∣ (q : ℤ) := by
        have := dvd_sub h hM3; rwa [sub_sub_cancel] at this
      exact hq (by exact_mod_cast this)

/-! ### Differences on the disk -/

/-- `(2 + 9s)^k − (2 + 9s')^k` is divisible by `9(s − s')`. -/
theorem disk_pow_sub_dvd (s s' : ℤ) (k : ℕ) :
    9 * (s - s') ∣ (2 + 9 * s) ^ k - (2 + 9 * s') ^ k := by
  have := sub_dvd_pow_sub_pow (2 + 9 * s) (2 + 9 * s') k
  rwa [show (2 + 9 * s) - (2 + 9 * s') = 9 * (s - s') by ring] at this

/-- `W_t(2 + 9s) − W_t(2 + 9s')` is divisible by `27(s − s')`. -/
theorem disk_wordVal_sub_dvd (s s' : ℤ) :
    ∀ t : List ℕ, 27 * (s - s') ∣ wordVal (2 + 9 * s) t - wordVal (2 + 9 * s') t
  | [] => by simp [wordVal]
  | a :: t => by
      have ih := disk_wordVal_sub_dvd s s' t
      have h9 : 9 * (s - s') ∣ wordVal (2 + 9 * s) t - wordVal (2 + 9 * s') t :=
        dvd_trans ⟨3, by ring⟩ ih
      obtain ⟨c, hc⟩ := disk_pow_sub_dvd s s' (a + 1)
      obtain ⟨d, hd⟩ := h9
      simp only [wordVal]
      exact ⟨(2 + 9 * s) ^ (a + 1) * d + wordVal (2 + 9 * s') t * c, by
        linear_combination (3 * (2 + 9 * s) ^ (a + 1)) * hd + (3 * wordVal (2 + 9 * s') t) * hc⟩

/-- **The gap factor on the disk (LTE).**  For `e = 3^v q`, `3 ∤ q`:
`(2+9s)^{2e} − (2+9s')^{2e} = 3^{v+2}(s − s')·m` with `3 ∤ m`. -/
theorem disk_gap_sub {v q : ℕ} (hq : ¬ 3 ∣ q) (s s' : ℤ) :
    ∃ m : ℤ, (2 + 9 * s) ^ (2 * (3 ^ v * q)) - (2 + 9 * s') ^ (2 * (3 ^ v * q)) =
      3 ^ (v + 2) * (s - s') * m ∧ ¬ (3 : ℤ) ∣ m := by
  have hx : (3 : ℤ) ∣ (2 + 9 * s) ^ 2 - 1 := ⟨1 + 12 * s + 27 * s ^ 2, by ring⟩
  have hy : (3 : ℤ) ∣ (2 + 9 * s') ^ 2 - 1 := ⟨1 + 12 * s' + 27 * s' ^ 2, by ring⟩
  obtain ⟨m, hm, hm3⟩ := lte_three hx hy v hq
  refine ⟨(4 + 9 * (s + s')) * m, ?_, ?_⟩
  · rw [pow_mul (2 + 9 * s), pow_mul (2 + 9 * s'), hm]; ring
  · intro h
    rcases Int.prime_three.dvd_mul.1 h with h | h
    · have : (3 : ℤ) ∣ (4 + 9 * (s + s')) - 3 * (1 + 3 * (s + s')) := dvd_sub h (dvd_mul_right _ _)
      norm_num [show (4 + 9 * (s + s')) - 3 * (1 + 3 * (s + s')) = (1 : ℤ) by ring] at this
    · exact hm3 h

/-- `3^{v+1} ∣ 1 − (2+9s)^{2e}` for `e = 3^v q`. -/
theorem disk_lambda_dvd {v q : ℕ} (hq : ¬ 3 ∣ q) (s : ℤ) :
    (3 : ℤ) ^ (v + 1) ∣ 1 - (2 + 9 * s) ^ (2 * (3 ^ v * q)) := by
  have hx : (3 : ℤ) ∣ (1 : ℤ) - 1 := by norm_num
  have hy : (3 : ℤ) ∣ (2 + 9 * s) ^ 2 - 1 := ⟨1 + 12 * s + 27 * s ^ 2, by ring⟩
  obtain ⟨m, hm, -⟩ := lte_three hx hy v hq
  refine ⟨-(1 + 12 * s + 27 * s ^ 2) * m, ?_⟩
  rw [one_pow] at hm
  rw [pow_mul (2 + 9 * s)]
  linear_combination hm

/-- The fresh collision value is divisible by 3 (`W ≡ 1`, `r^{2e} ≡ 1 mod 3`). -/
theorem three_dvd_pair_disk (e : ℕ) (s : ℤ) (t t' : List ℕ) :
    (3 : ℤ) ∣ wordVal (2 + 9 * s) t - (2 + 9 * s) ^ (2 * e) * wordVal (2 + 9 * s) t' := by
  obtain ⟨m1, h1⟩ := wordVal_int_eq (2 + 9 * s) t
  obtain ⟨m2, h2⟩ := wordVal_int_eq (2 + 9 * s) t'
  have hr : (3 : ℤ) ∣ (2 + 9 * s) ^ 2 - 1 := ⟨1 + 12 * s + 27 * s ^ 2, by ring⟩
  obtain ⟨c, hc⟩ := three_dvd_pow_sub_one hr e
  rw [h1, h2, pow_mul]
  exact ⟨m1 - c - 3 * c * m2 - m2, by linear_combination (-(1 + 3 * m2)) * hc⟩

/-! ### The zoom identity and the transversal levels `L ≥ v` -/

/-- **The zoom identity.**  A common prefix `p` factors out of the collision value:
`F_e(p ++ t, p ++ t') = (1 − r^{2e})(W_p − 3^{|p|} r^{S_p}) + 3^{|p|} r^{S_p} F_e(t, t')`. -/
@[blueprint (title := "Zoom identity: a common prefix p of a word pair factors the collision value as Lambda_e U_p + 3^|p| r^(S_p) F_e(tails)")]
theorem pair_zoom {R : Type*} [CommRing R] (r : R) (e : ℕ) (p t t' : List ℕ) :
    wordVal r (p ++ t) - r ^ (2 * e) * wordVal r (p ++ t') =
      (1 - r ^ (2 * e)) * (wordVal r p - 3 ^ p.length * r ^ letterSum p) +
        3 ^ p.length * r ^ letterSum p * (wordVal r t - r ^ (2 * e) * wordVal r t') := by
  rw [wordVal_append, wordVal_append]; ring

/-- **Transversality at common prefix `≥ v`.**  For `e = 3^v q` (`3 ∤ q`, `v ≥ 1`) and a common
prefix of length `v`, the collision value on the disk satisfies
`F(s) − F(s') = 3^{v+2}(s − s')·m` with `3 ∤ m`. -/
theorem disk_pair_sub_of_prefix {v q : ℕ} (hq : ¬ 3 ∣ q) (hv : 1 ≤ v) (p t t' : List ℕ)
    (hp : p.length = v) (s s' : ℤ) :
    ∃ m : ℤ, (wordVal (2 + 9 * s) (p ++ t) -
        (2 + 9 * s) ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s) (p ++ t')) -
      (wordVal (2 + 9 * s') (p ++ t) -
        (2 + 9 * s') ^ (2 * (3 ^ v * q)) * wordVal (2 + 9 * s') (p ++ t')) =
      3 ^ (v + 2) * (s - s') * m ∧ ¬ (3 : ℤ) ∣ m := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  rw [pair_zoom, pair_zoom, hp]
  obtain ⟨m₁, hm₁, hm₁3⟩ := disk_gap_sub (v := u + 1) hq s s'
  obtain ⟨lam, hlam⟩ := disk_lambda_dvd (v := u + 1) hq s'
  obtain ⟨mW, hW⟩ := wordVal_int_eq (2 + 9 * s) p
  obtain ⟨c1, hc1⟩ := disk_wordVal_sub_dvd s s' p
  obtain ⟨c2, hc2⟩ := disk_pow_sub_dvd s s' (letterSum p)
  obtain ⟨d1, hd1⟩ := disk_wordVal_sub_dvd s s' t
  obtain ⟨d2, hd2⟩ := disk_wordVal_sub_dvd s s' t'
  obtain ⟨τ, hτ⟩ := three_dvd_pair_disk (3 ^ (u + 1) * q) s' t t'
  generalize (2 + 9 * s) ^ (2 * (3 ^ (u + 1) * q)) = A at *
  generalize (2 + 9 * s') ^ (2 * (3 ^ (u + 1) * q)) = B at *
  generalize wordVal (2 + 9 * s) p = P at *
  generalize wordVal (2 + 9 * s') p = P' at *
  generalize (2 + 9 * s) ^ letterSum p = Sa at *
  generalize (2 + 9 * s') ^ letterSum p = Sb at *
  generalize wordVal (2 + 9 * s) t = Ta at *
  generalize wordVal (2 + 9 * s') t = Tb at *
  generalize wordVal (2 + 9 * s) t' = Qa at *
  generalize wordVal (2 + 9 * s') t' = Qb at *
  refine ⟨-m₁ + 3 * (-m₁ * (mW - 3 ^ u * Sa) + 3 * lam * (c1 - 3 ^ u * c2) +
    Sa * (d1 - A * d2 - 3 ^ u * m₁ * Qb) + τ * c2), ?_, ?_⟩
  · have eA : A = B + 3 ^ (u + 1 + 2) * (s - s') * m₁ := by linear_combination hm₁
    have eB : B = 1 - 3 ^ (u + 1 + 1) * lam := by linear_combination -hlam
    have eP' : P' = P - 27 * (s - s') * c1 := by linear_combination -hc1
    have eSa : Sa = Sb + 9 * (s - s') * c2 := by linear_combination hc2
    have eTa : Ta = Tb + 27 * (s - s') * d1 := by linear_combination hd1
    have eQa : Qa = Qb + 27 * (s - s') * d2 := by linear_combination hd2
    have eTb : Tb = B * Qb + 3 * τ := by linear_combination hτ
    subst eA eP' eSa eTa eQa eTb hW eB
    ring
  · intro h
    apply hm₁3
    have h2 : (3 : ℤ) ∣ 3 * (-m₁ * (mW - 3 ^ u * Sa) + 3 * lam * (c1 - 3 ^ u * c2) +
        Sa * (d1 - A * d2 - 3 ^ u * m₁ * Qb) + τ * c2) := dvd_mul_right _ _
    have := (dvd_add_left h2).1 h
    rwa [dvd_neg] at this

/-- **Root count at common prefix `≥ v`.**  For `e = 3^v q` (`3 ∤ q`, `v ≥ 1`) and words sharing
their first `v` letters, at most `3^{v+1}` disk parameters `s < 3^n` collide mod `3^{n+1}`. -/
@[blueprint (title := "Zoom: a word pair whose common prefix has length at least v_3(e) collides for at most 3^(v+1) disk parameters")]
theorem diskCount_le_of_prefix {v q : ℕ} (hq : ¬ 3 ∣ q) (hv : 1 ≤ v) (n : ℕ) (w w' : List ℕ)
    (hlen : v ≤ w.length) (hpre : w.take v = w'.take v) :
    diskCount (3 ^ v * q) n w w' ≤ 3 ^ (v + 1) := by
  rcases le_or_gt n v with hn | hn
  · exact (diskCount_le_pow _ n w w').trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hw : w = w.take v ++ w.drop v := (List.take_append_drop v w).symm
  have hw' : w' = w.take v ++ w'.drop v := by rw [hpre]; exact (List.take_append_drop v w').symm
  have hplen : (w.take v).length = v := by simp; omega
  unfold diskCount
  have hc := card_le_of_modEq_pow (S := (range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
      wordVal (2 + 9 * (s : ℤ)) w - (2 + 9 * (s : ℤ)) ^ (2 * (3 ^ v * q)) *
        wordVal (2 + 9 * (s : ℤ)) w')) (M := n) (j := n - v - 1) (filter_subset _ _) (by
    intro s hs s' hs'
    have h1 := (mem_filter.1 hs).2
    have h2 := (mem_filter.1 hs').2
    rw [hw, hw'] at h1 h2
    obtain ⟨m, hm, hm3⟩ := disk_pair_sub_of_prefix hq hv (w.take v) (w.drop v) (w'.drop v) hplen
      (s : ℤ) (s' : ℤ)
    have hD : (3 : ℤ) ^ (v + 2) * 3 ^ (n - v - 1) ∣ 3 ^ (v + 2) * ((s - s') * m) := by
      rw [← pow_add, show v + 2 + (n - v - 1) = n + 1 by omega, ← mul_assoc, ← hm]
      exact dvd_sub h1 h2
    have hD2 := (mul_dvd_mul_iff_left (by positivity)).1 hD
    have hcop : IsCoprime ((3 : ℤ) ^ (n - v - 1)) m :=
      ((Int.prime_three.coprime_iff_not_dvd).2 hm3).pow_left
    have hd := hcop.dvd_of_dvd_mul_right hD2
    have : s' ≡ s [MOD 3 ^ (n - v - 1)] := by rw [Nat.modEq_iff_dvd]; push_cast; exact hd
    exact this.symm)
  calc _ ≤ 3 ^ (n - (n - v - 1)) := hc
    _ = 3 ^ (v + 1) := by congr 1; omega

/-! ### The prefix weight -/

/-- Step `k` of the prefix filter: the letters at position `k` agree. -/
def AgreeStep (k : ℕ) (l l' : List ℕ) : Prop := l[k]? = l'[k]?

open Classical in
/-- Two fresh letters agree with weight `Σ_a 4^{-(a+1)} = 1/3`. -/
theorem agreeStep_weight (k : ℕ) (l l' : List ℕ) (hl : l.length = k) (hl' : l'.length = k) :
    ∑' q : ℕ × ℕ, letG q * (if AgreeStep k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0) ≤
      1 / 3 := by
  have hf : ∀ q : ℕ × ℕ, letG q * (if AgreeStep k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0)
      = if q.1 = q.2 then letG q else 0 := by
    intro q
    have : AgreeStep k (l ++ [q.1]) (l' ++ [q.2]) ↔ q.1 = q.2 := by
      unfold AgreeStep
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [hl, hl']
    by_cases h : q.1 = q.2
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]
  simp_rw [hf]
  have hinj : Function.Injective (fun a : ℕ => (a, a)) := fun a b h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq (f := fun q : ℕ × ℕ => if q.1 = q.2 then letG q else 0) (by
    intro q hq
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
    exact ⟨q.1, Prod.ext rfl hq.1⟩)]
  simp only [if_true]
  have : ∀ a : ℕ, letG (a, a) = (1 / 4 : ℝ) ^ (a + 1) := by
    intro a; unfold letG; rw [← mul_pow]; norm_num
  simp_rw [this, NormalNumbers.CollatzMirror.Ratio.tsum_quarter_pow_succ]
  exact le_rfl

/-- Pairs whose common prefix has length at least `v_3 e`. -/
def PrefixGe (e : ℕ) (w w' : List ℕ) : Prop :=
  w.take (e.factorization 3) = w'.take (e.factorization 3)

theorem prefixEv_of_take_eq {v m : ℕ} (hm : m ≤ v) {w w' : List ℕ} (h : w.take v = w'.take v) :
    PrefixEv AgreeStep 0 m w w' := by
  intro k _ hk
  unfold AgreeStep
  have := congrArg (fun l : List ℕ => l[k]?) h
  simp only [List.getElem?_take] at this ⊢
  simp only [show k < k + 1 by omega, if_true]
  simpa [show k < v by omega] using this

open Classical in
/-- **The pairs with common prefix `≥ v_3 e` carry at most `9`.** -/
@[blueprint (title := "Zoom: the word pairs with common prefix at least v_3(e) contribute at most 9 to the disk collision count, uniformly in the depth")]
theorem diskCollOf_prefixGe_le {e : ℕ} (he : 3 ∣ e) (he0 : 0 < e) (n : ℕ) :
    diskCollOf PrefixGe e n ≤ 9 := by
  set v := e.factorization 3 with hvdef
  set q := ordCompl[3] e with hqdef
  have heq : 3 ^ v * q = e := Nat.ordProj_mul_ordCompl_eq_self e 3
  have hq : ¬ 3 ∣ q := Nat.not_dvd_ordCompl Nat.prime_three he0.ne'
  have hv : 1 ≤ v := (Nat.prime_three.dvd_iff_one_le_factorization he0.ne').1 he
  set m := min v n with hmdef
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if PrefixGe e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (m + 2) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : PrefixGe e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq (min_le_left v n) hP), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (m + 1) := by
        rcases le_or_gt v n with hvn | hvn
        · have := diskCount_le_of_prefix hq hv n (List.ofFn p.1) (List.ofFn p.2)
            (by simp; omega) hP
          rw [heq] at this
          rw [show m = v from min_eq_left hvn]
          exact_mod_cast this
        · have := diskCount_le_pow e n (List.ofFn p.1) (List.ofFn p.2)
          rw [show m = n from min_eq_right hvn.le]
          calc (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ n := by exact_mod_cast this
            _ ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (m + 2) := by
        rw [div_le_iff₀ (by positivity), pow_succ, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (m + 2) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (m + 2) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (m + 2) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (PrefixGe e) e n) hs2
    _ = 3 ^ (m + 2) * prefixMass AgreeStep 0 m n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (m + 2) * (1 / 3) ^ (m - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n m (min_le_right v n)
    _ = 9 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

/-! ### The zoom levels below `v_3 e`, the node, and the edge -/

/-- Zoom level `L`: the common prefix has length exactly `L`. -/
def ZoomLevel (L : ℕ) (_e : ℕ) (w w' : List ℕ) : Prop :=
  w.take L = w'.take L ∧ w.take (L + 1) ≠ w'.take (L + 1)

/-- Pairs disagreeing within their first `v` letters sit on a zoom level `L < v`. -/
theorem zoom_cover (e : ℕ) {w w' : List ℕ} :
    ∀ v : ℕ, w.take v ≠ w'.take v → ∃ L < v, ZoomLevel L e w w'
  | 0, h => absurd (by simp) h
  | v + 1, h => by
      by_cases hv : w.take v = w'.take v
      · exact ⟨v, by omega, hv, h⟩
      · obtain ⟨L, hL, hz⟩ := zoom_cover e v hv
        exact ⟨L, by omega, hz⟩

open Classical in
/-- **The zoom decomposition of the disk collision count.** -/
theorem diskColl_le_zoom (e n : ℕ) :
    diskColl e n ≤ ∑ L ∈ range (e.factorization 3), diskCollOf (ZoomLevel L) e n +
      diskCollOf PrefixGe e n := by
  unfold diskColl diskCollOf
  have hsL : ∀ L ∈ range (e.factorization 3), Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      wt p.1 * wt p.2 * (if ZoomLevel L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0)) :=
    fun L _ => summable_stratum_term (ZoomLevel L e) e n
  have hsG := summable_stratum_term (PrefixGe e) e n
  rw [← Summable.tsum_finsetSum hsL, ← Summable.tsum_add (summable_sum hsL) hsG]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_diskColl_term e n)
    ((summable_sum hsL).add hsG)
  have hnn : ∀ Q : Prop, 0 ≤ wt p.1 * wt p.2 * (if Q then
      (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) :=
    fun Q => stratum_term_nonneg Q e n p
  by_cases hG : PrefixGe e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hG]
    have := sum_nonneg fun L (_ : L ∈ range (e.factorization 3)) =>
      hnn (ZoomLevel L e (List.ofFn p.1) (List.ofFn p.2))
    linarith
  · obtain ⟨L, hL, hz⟩ := zoom_cover e (e.factorization 3) hG
    rw [if_neg hG, mul_zero, add_zero]
    have := single_le_sum (f := fun L => wt p.1 * wt p.2 *
        (if ZoomLevel L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0))
      (fun L _ => hnn _) (mem_range.2 hL)
    simp only [if_pos hz] at this
    exact this

/-- **Open node (lap 36): each zoom level below `v_3 e` carries `O(1)`.**  At level `L < v`
(`v = v_3 e ≥ 2`) the pair is `(p ++ a :: t, p ++ a' :: t')` with `a ≠ a'`; odd `a − a'` gives
no roots, even `a' − a = 2d` gives the **targeted problem** `T + F_{e₁}(t, t')` with
`e₁ = |e + d|` and a target `T` of valuation `v − L`.  For `L ≤ v − 2` and `3 ∤ e₁` it is
transversal; at `L = v − 1` the slopes tie (the tied problem, a shifted copy of `v = 1`);
`3 ∣ e₁` recurses.  Probe (`zoom.py`, `n = 9`, 320k pairs): per level `1.3`–`2.3` for
`e = 9, 27, 81`. -/
def ZoomLevelBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L < e.factorization 3 → diskCollOf (ZoomLevel L) e n ≤ C

/-- **Open node (lap 36), weak form: zoom level `L` carries `O(3^L)`.**  This is all the edge to
`Deep8BoundedPos` needs (`Σ_{L < v} 3^L < 3^{v_3 e} ≤ e`).  Since the level-`L` prefix weight is
`3^{-L}`, it asks for a conditional (targeted-problem) contribution of `O(9^L)`. -/
def ZoomLevelBoundedExp : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L < e.factorization 3 → diskCollOf (ZoomLevel L) e n ≤ C * 3 ^ L

theorem zoomLevelBoundedExp_of_bounded (h : ZoomLevelBounded) : ZoomLevelBoundedExp := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, fun e n L he hL => ?_⟩
  have h1 : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have := hC e n L he hL
  have : C ≤ |C| := le_abs_self C
  nlinarith [abs_nonneg C]

/-- `Deep8` is empty when `v_3 e = 1` (`newton_height`: `v_3 c_3 = 6`). -/
theorem diskCollOf_deep8_eq_zero {q : ℕ} (hq : ¬ 3 ∣ q) (n : ℕ) :
    diskCollOf Deep8 (3 * q) n = 0 := by
  unfold diskCollOf
  refine (tsum_congr fun p => ?_).trans tsum_zero
  rw [if_neg, mul_zero]
  intro h
  have := (newton_height (v := 1) hq (List.ofFn p.1) (List.ofFn p.2)).2
  rw [pow_one] at this
  exact this (by simpa using h.2.2)

theorem sum_three_pow_le (v : ℕ) : ∑ L ∈ range v, (3 : ℝ) ^ L ≤ 3 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, pow_succ]
    have : (0 : ℝ) ≤ 3 ^ v := by positivity
    linarith

/-- **Edge (lap 36): the zoom levels close `Deep8`.**  For `9 ∣ e` the whole disk collision count
is at most `9 + Σ_{L < v_3 e} C 3^L ≤ 9 + C e`; for `v_3 e = 1`, `Deep8` is empty. -/
@[blueprint (title := "Objective B: Deep8BoundedPos follows from the weak zoom-level bound (level L of a gap 9 | e carries O(3^L))")]
theorem deep8BoundedPos_of_zoomLevelExp (h : ZoomLevelBoundedExp) : Deep8BoundedPos := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| + 9, fun e n he he0 => ?_⟩
  have he1 : (0 : ℝ) ≤ e := e.cast_nonneg
  have hC0 : 0 ≤ |C| := abs_nonneg C
  by_cases h9 : 9 ∣ e
  · have hpe : ((3 ^ e.factorization 3 : ℕ) : ℝ) ≤ e := by
      exact_mod_cast Nat.ordProj_le 3 he0.ne'
    push_cast at hpe
    have h1 := tsum_stratum_le_diskColl e n (Deep8 e)
    have h2 := diskColl_le_zoom e n
    have h3 := diskCollOf_prefixGe_le he he0 n
    have h4 : ∑ L ∈ range (e.factorization 3), diskCollOf (ZoomLevel L) e n ≤
        ∑ L ∈ range (e.factorization 3), |C| * 3 ^ L :=
      sum_le_sum fun L hL => (hC e n L h9 (mem_range.1 hL)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    rw [← mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left (sum_three_pow_le (e.factorization 3)) hC0
    change diskCollOf Deep8 e n ≤ _ at h1
    nlinarith
  · obtain ⟨q, rfl⟩ := he
    have hq : ¬ 3 ∣ q := fun ⟨k, hk⟩ => h9 ⟨k, by omega⟩
    rw [diskCollOf_deep8_eq_zero hq n]
    positivity

/-- **Corollary (lap 36): objective B from `Cubic7Bounded` and the weak zoom-level bound.** -/
@[blueprint (title := "Objective B: DiskMeanBounded follows from Cubic7Bounded and the weak zoom-level bound")]
theorem diskMeanBounded_of_cubic7_zoomLevelExp (hc : Cubic7Bounded) (hz : ZoomLevelBoundedExp) :
    DiskMeanBounded :=
  diskMeanBounded_of_cubic7_deep8Pos hc (deep8BoundedPos_of_zoomLevelExp hz)

end NormalNumbers.CollatzMirror.Sibling
