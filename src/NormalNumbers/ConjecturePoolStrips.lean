/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTransfer

/-!
# The bottom strip of the ternary site triangle of the powers of two

Column `j` of the triangle reads the digits of `2^n` at positions `j-1, …, j-r`
(position `0` is the units digit).  As an integer below `3^r` this word is
`stripWord n j r = 2^n % 3^j / 3^(j-r)`.

* `stripWord_period_card`, `stripWord_period_card_top`: the exact law over one
  full period `2 * 3^(j-1)` of `2^n` modulo `3^j`.
* `abs_stripWord_card_sub_le_period`: any interval of exponents, with error at
  most one period's worth of a word.
* `abs_stripWord_card_sub_le`: any interval of exponents, with square-root
  error `3^⌈j/2⌉ (1 + j log 3)^2` (Theorem A of the strips note).
* `StripWordDecay`, `StripFourierDecay`: named open statements about a strip of
  positive area.  Nothing is proved about them here.

Paper source: `docs/conjecture-pool/strips.md`, Part A and section C3.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Finset

/-- The digits of `2^n` at positions `j-1, …, j-r`, read as an integer below `3^r`. -/
def stripWord (n j r : ℕ) : ℕ := 2 ^ n % 3 ^ j / 3 ^ (j - r)

/-! ### The site point as a residue -/

private theorem point_two_three (n j : ℕ) :
    point 2 3 n j = ((2 ^ n % 3 ^ j : ℕ) : ℚ) / (3 : ℚ) ^ j := by
  unfold point
  have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℚ) (m := 2 ^ n) (n := 3 ^ j)
  push_cast at h
  exact h

/-- The word is the depth-`r` ternary cell of the site point. -/
theorem point_mem_cell_iff_stripWord {n j r : ℕ} (hr : r ≤ j) (w : ℕ) :
    point 2 3 n j ∈ Set.Ico ((w : ℚ) / 3 ^ r) (((w : ℚ) + 1) / 3 ^ r) ↔ stripWord n j r = w := by
  rw [point_two_three, Set.mem_Ico, stripWord]
  set R := 2 ^ n % 3 ^ j
  set L := 3 ^ (j - r)
  have hL : 0 < L := by positivity
  have hj : (3 : ℚ) ^ j = 3 ^ r * L := by
    simp only [L]; push_cast; rw [← pow_add, Nat.add_sub_cancel' hr]
  have h3r : (0 : ℚ) < 3 ^ r := by positivity
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  rw [hj, div_le_div_iff₀ h3r (by positivity), div_lt_div_iff₀ (by positivity) h3r]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : w * L ≤ R := by
      have : (w : ℚ) * L ≤ R := by nlinarith
      exact_mod_cast this
    have h2' : R < (w + 1) * L := by
      have : (R : ℚ) < (w + 1) * L := by nlinarith
      exact_mod_cast this
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL).mpr h2')
    · exact (Nat.le_div_iff_mul_le hL).mpr h1'
  · intro h
    have h1' : w * L ≤ R := h ▸ Nat.div_mul_le_self R L
    have h2' : R < (w + 1) * L := by
      have := Nat.lt_div_mul_add (a := R) hL
      rw [h] at this; linarith
    have h1q : (w : ℚ) * L ≤ R := by exact_mod_cast h1'
    have h2q : (R : ℚ) < (w + 1) * L := by exact_mod_cast h2'
    constructor <;> nlinarith


/-! ### The order of `2` modulo `3^j` and one full period -/

private theorem totient_three_pow {j : ℕ} (hj : 1 ≤ j) : Nat.totient (3 ^ j) = 2 * 3 ^ (j - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_three (by omega)]; ring

private theorem orderOf_two_zmod {j : ℕ} (hj : 1 ≤ j) :
    orderOf (2 : ZMod (3 ^ j)) = 2 * 3 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h4 : orderOf ((2 : ZMod (3 ^ (k + 1))) ^ 2) = 3 ^ k := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) k
    convert this using 2; push_cast; norm_num
  set o := orderOf (2 : ZMod (3 ^ (k + 1))) with ho
  rw [orderOf_pow' _ two_ne_zero] at h4
  have hdvd : o ∣ 2 * 3 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    have h := Nat.ModEq.pow_totient (x := 2) (n := 3 ^ (k + 1))
      ((Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num))
    rw [totient_three_pow (by omega), Nat.add_sub_cancel] at h
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at this; exact this
  rcases Nat.even_or_odd o with he | hodd
  · have hg : Nat.gcd o 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp he)
    rw [hg] at h4
    have := Nat.div_mul_cancel (even_iff_two_dvd.mp he)
    rw [h4] at this; omega
  · exfalso
    have hg : Nat.gcd o 2 = 1 := by
      rw [Nat.gcd_comm]; exact (Nat.coprime_two_left.mpr hodd)
    rw [hg, Nat.div_one] at h4
    have hpow : (2 : ZMod (3 ^ (k + 1))) ^ o = 1 := pow_orderOf_eq_one _
    have h3 := congrArg (ZMod.castHom (dvd_pow_self 3 (by omega : k + 1 ≠ 0)) (ZMod 3)) hpow
    simp only [map_pow, map_one, map_ofNat] at h3
    obtain ⟨m, hm⟩ := hodd
    rw [hm, pow_succ, pow_mul] at h3
    have : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [this, one_pow, one_mul] at h3
    exact absurd h3 (by decide)

/-- Over one period, `n ↦ 2^n % 3^j` is a bijection onto the residues prime to `3`. -/
private theorem card_filter_pow_mod {j : ℕ} (hj : 1 ≤ j) (Q : ℕ → Prop) [DecidablePred Q]
    (s : ℕ) :
    ((Ico s (s + 2 * 3 ^ (j - 1))).filter fun n => Q (2 ^ n % 3 ^ j)).card =
      ((range (3 ^ j)).filter fun x => Nat.Coprime 3 x ∧ Q x).card := by
  set P := 2 * 3 ^ (j - 1)
  have hper : Function.Periodic (fun n => Q (2 ^ n % 3 ^ j)) P := by
    intro n
    simp only
    congr 1
    have h := Nat.ModEq.pow_totient (x := 2) (n := 3 ^ j)
      ((Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num))
    rw [totient_three_pow hj] at h
    rw [pow_add]
    exact (Nat.ModEq.mul_left _ h).trans (by rw [mul_one])
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ hper, Nat.count_eq_card_filter_range]
  set f : ℕ → ℕ := fun n => 2 ^ n % 3 ^ j
  have hinj : Set.InjOn f (range P) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : ((2 ^ a : ℕ) : ZMod (3 ^ j)) = ((2 ^ b : ℕ) : ZMod (3 ^ j)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hab
    push_cast at h1
    have hfin : IsOfFinOrder (2 : ZMod (3 ^ j)) := by
      apply orderOf_pos_iff.mp; rw [orderOf_two_zmod hj]; positivity
    rw [hfin.pow_inj_mod, orderOf_two_zmod hj, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1
  have hsub : (range P).image f ⊆ (range (3 ^ j)).filter (Nat.Coprime 3) := by
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨n, -, rfl⟩ := hx
    simp only [mem_filter, mem_range, f]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hc : Nat.Coprime (3 ^ j) (2 ^ n) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have : Nat.Coprime (3 ^ j) (2 ^ n % 3 ^ j) := by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc
    exact (Nat.coprime_pow_left_iff (by omega) _ _).mp this
  have hcardU : ((range (3 ^ j)).filter (Nat.Coprime 3)).card = P := by
    show _ = 2 * 3 ^ (j - 1)
    rw [← totient_three_pow hj, Nat.totient]
    congr 1; ext x; simp only [mem_filter, mem_range]
    rw [Nat.coprime_pow_left_iff (by omega)]
  have heq : (range P).image f = (range (3 ^ j)).filter (Nat.Coprime 3) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hinj, hcardU, card_range]
  calc ((range P).filter fun n => Q (f n)).card
      = (((range P).filter fun n => Q (f n)).image f).card :=
        (card_image_of_injOn (hinj.mono (fun x hx => by simp at hx ⊢; exact hx.1))).symm
    _ = (((range P).image f).filter Q).card := by rw [Finset.filter_image]
    _ = _ := by rw [heq, filter_filter]

/-- **Period law.**  Below the top of the residue, every word of length `r < j`
occurs exactly `2 * 3^(j-1-r)` times in any `2 * 3^(j-1)` consecutive exponents. -/
theorem stripWord_period_card {j r : ℕ} (hr : r < j) {w : ℕ} (hw : w < 3 ^ r) (s : ℕ) :
    ((Finset.Ico s (s + 2 * 3 ^ (j - 1))).filter fun n => stripWord n j r = w).card =
      2 * 3 ^ (j - 1 - r) := by
  unfold stripWord
  rw [card_filter_pow_mod (by omega) (fun x => x / 3 ^ (j - r) = w) s]
  set L := 3 ^ (j - r)
  have hL : 0 < L := by positivity
  have hjL : 3 ^ j = 3 ^ r * L := by simp only [L]; rw [← pow_add, Nat.add_sub_cancel' hr.le]
  have hset : ((range (3 ^ j)).filter fun x => Nat.Coprime 3 x ∧ x / L = w) =
      (Ico (w * L) (w * L + L)).filter fun x => Nat.Coprime L x := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    rw [show Nat.Coprime L x ↔ Nat.Coprime 3 x from Nat.coprime_pow_left_iff (by omega : 0 < j - r) _ _]
    constructor
    · rintro ⟨-, hc, hx⟩
      refine ⟨⟨?_, ?_⟩, hc⟩
      · rw [← hx]; exact Nat.div_mul_le_self x _
      · have := Nat.lt_div_mul_add (a := x) hL; rw [hx] at this; exact this
    · rintro ⟨⟨h1, h2⟩, hc⟩
      refine ⟨?_, hc, ?_⟩
      · rw [hjL]
        calc x < w * L + L := h2
          _ = (w + 1) * L := by ring
          _ ≤ 3 ^ r * L := Nat.mul_le_mul_right _ hw
      · apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL).mpr (by linarith))
        · exact (Nat.le_div_iff_mul_le hL).mpr h1
  rw [hset, Nat.filter_coprime_Ico_eq_totient, totient_three_pow (by omega)]
  congr 2; omega


/-- **Period law at full length.**  When the word is the whole residue modulo
`3^r`, the words prime to three occur once per period and the others never. -/
theorem stripWord_period_card_top {r : ℕ} (hr : 1 ≤ r) {w : ℕ} (hw : w < 3 ^ r) (s : ℕ) :
    ((Finset.Ico s (s + 2 * 3 ^ (r - 1))).filter fun n => stripWord n r r = w).card =
      if w % 3 = 0 then 0 else 1 := by
  unfold stripWord
  rw [card_filter_pow_mod hr (fun x => x / 3 ^ (r - r) = w) s]
  simp only [Nat.sub_self, pow_zero, Nat.div_one]
  have hc : Nat.Coprime 3 w ↔ ¬ w % 3 = 0 := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.dvd_iff_mod_eq_zero]
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx, rfl⟩
    exact (hc.mp hx) h
  · rw [card_eq_one]; refine ⟨w, ?_⟩
    ext x; simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨-, -, rfl⟩; rfl
    · rintro rfl; exact ⟨hw, hc.mpr h, rfl⟩


/-! ### Any interval: full periods and a remainder -/

private theorem card_filter_Ico_add (p : ℕ → Prop) [DecidablePred p] (s a b : ℕ) :
    ((Ico s (s + (a + b))).filter p).card =
      ((Ico s (s + a)).filter p).card + ((Ico (s + a) (s + a + b)).filter p).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
    ← filter_union, Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]

private theorem stripWord_card_mul_period {j r : ℕ} (hr : r < j) {w : ℕ} (hw : w < 3 ^ r)
    (s q : ℕ) :
    ((Ico s (s + q * (2 * 3 ^ (j - 1)))).filter fun n => stripWord n j r = w).card =
      q * (2 * 3 ^ (j - 1 - r)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, card_filter_Ico_add, ih, stripWord_period_card hr hw, add_mul, one_mul]

/-- **Any interval, period-size error.**  Over `T` consecutive exponents the
count of a word of length `r < j` is `T / 3^r` up to `2 * 3^(j-1-r)`. -/
theorem abs_stripWord_card_sub_le_period {j r : ℕ} (hr : r < j) {w : ℕ} (hw : w < 3 ^ r)
    (s T : ℕ) :
    |(((Finset.Ico s (s + T)).filter fun n => stripWord n j r = w).card : ℝ) - (T : ℝ) / 3 ^ r|
      ≤ 2 * 3 ^ (j - 1 - r) := by
  set P := 2 * 3 ^ (j - 1)
  set C := 2 * 3 ^ (j - 1 - r)
  have hP : 0 < P := by positivity
  have hT : T = T / P * P + T % P := (Nat.div_add_mod' T P).symm
  set q := T / P
  set ρ := T % P
  have hρ : ρ < P := Nat.mod_lt _ hP
  have hPC : (P : ℝ) = C * 3 ^ r := by
    simp only [P, C]; push_cast
    rw [mul_assoc, ← pow_add]; congr 2; omega
  set c := ((Ico (s + q * P) (s + q * P + ρ)).filter fun n => stripWord n j r = w).card
  have hc : c ≤ C := by
    calc c ≤ ((Ico (s + q * P) (s + q * P + P)).filter fun n => stripWord n j r = w).card :=
          card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))
      _ = C := stripWord_period_card hr hw _
  have hcount : ((Ico s (s + T)).filter fun n => stripWord n j r = w).card = q * C + c := by
    conv_lhs => rw [hT]
    rw [card_filter_Ico_add, stripWord_card_mul_period hr hw]
  rw [hcount]
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  have hTr : (T : ℝ) / 3 ^ r = q * C + ρ / 3 ^ r := by
    rw [hT]; push_cast; rw [hPC]; field_simp
  have hρr : (ρ : ℝ) / 3 ^ r ≤ C := by
    rw [div_le_iff₀ h3, ← hPC]; exact_mod_cast hρ.le
  have hρ0 : (0 : ℝ) ≤ ρ / 3 ^ r := by positivity
  have hcR : (c : ℝ) ≤ C := by exact_mod_cast hc
  have hCR : (C : ℝ) = 2 * 3 ^ (j - 1 - r) := by
    show ((2 * 3 ^ (j - 1 - r) : ℕ) : ℝ) = _; push_cast; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hTr, abs_le]; push_cast
  constructor <;> linarith


/-! ### Additive characters `e(x) = exp(2πix)` -/

private noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

private theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

private theorem ee_intCast (m : ℤ) : ee m = 1 := by
  unfold ee; rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩

private theorem ee_add_int (x : ℝ) (m : ℤ) : ee (x + m) = ee x := by
  rw [ee_add, ee_intCast, mul_one]

private theorem ee_nat_mul (k : ℕ) (x : ℝ) : ee (k * x) = ee x ^ k := by
  unfold ee; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

private theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem ee_zero : ee 0 = 1 := by simpa using ee_intCast 0

private theorem ee_fract (x : ℝ) : ee (Int.fract x) = ee x := by
  rw [← ee_add_int (Int.fract x) ⌊x⌋, Int.fract_add_floor]


private theorem ee_eq_one {x : ℝ} (h : ee x = 1) : ∃ m : ℤ, x = m := by
  unfold ee at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (x : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ h2; rw [hm]; ring
  exact_mod_cast this

/-! ### Geometric sums -/

private theorem two_mul_le_sin_pi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  have hpi := Real.pi_pos
  rcases le_total x (1 / 2) with hx | hx
  · have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * x) = 2 * x by field_simp] at this
    nlinarith
  · have h' : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) by field_simp] at this
    rw [h']; nlinarith
private theorem norm_ee_sub_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    4 * x * (1 - x) ≤ ‖ee x - 1‖ := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have := two_mul_le_sin_pi h0 h1
  rw [Real.norm_eq_abs]
  calc 4 * x * (1 - x) ≤ 2 * Real.sin (Real.pi * x) := by linarith
    _ ≤ |2 * Real.sin (Real.pi * x)| := le_abs_self _
private theorem norm_geom_ee_le (θ : ℝ) (hθ : 0 < Int.fract θ) (K : ℕ) :
    ‖∑ k ∈ range K, ee θ ^ k‖ ≤ 1 / (2 * Int.fract θ * (1 - Int.fract θ)) := by
  set x := Int.fract θ
  have hx1 : x < 1 := Int.fract_lt_one θ
  have hpos : 0 < 4 * x * (1 - x) := by nlinarith
  have hb := norm_ee_sub_one hθ.le hx1.le
  rw [← ee_fract θ]
  have hne : ee x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hb; linarith
  have hz1 : ee x ≠ 1 := fun h => hne (by rw [h, sub_self])
  rw [geom_sum_eq hz1, norm_div]
  have hnum : ‖ee x ^ K - 1‖ ≤ 2 := by
    calc ‖ee x ^ K - 1‖ ≤ ‖ee x ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ee, one_pow, norm_one]; norm_num
  rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
  calc ‖ee x ^ K - 1‖ ≤ 2 := hnum
    _ = 1 / (2 * x * (1 - x)) * (4 * x * (1 - x)) := by
        have : x ≠ 0 := hθ.ne'
        have : 1 - x ≠ 0 := by linarith
        field_simp; ring
    _ ≤ 1 / (2 * x * (1 - x)) * ‖ee x - 1‖ := by
        apply mul_le_mul_of_nonneg_left hb; have : 0 < 2 * x * (1 - x) := by nlinarith
        positivity
/-! ### Harmonic sums -/

private theorem sum_inv_Ico_le (Q : ℕ) : ∑ a ∈ Ico 1 Q, (1 : ℝ) / a ≤ 1 + Real.log Q := by
  refine le_trans ?_ (harmonic_le_one_add_log Q)
  rw [harmonic_eq_sum_Icc]; push_cast
  simp only [one_div]
  exact sum_le_sum_of_subset_of_nonneg (fun a ha => by
    simp only [mem_Ico, mem_Icc] at ha ⊢; omega) (fun _ _ _ => by positivity)
private theorem sum_geomBound (Q : ℕ) :
    ∑ a ∈ Ico 1 Q, 1 / (2 * ((a : ℝ) / Q) * (1 - a / Q)) = Q * ∑ a ∈ Ico 1 Q, (1 : ℝ) / a := by
  have hterm : ∀ a ∈ Ico 1 Q, 1 / (2 * ((a : ℝ) / Q) * (1 - a / Q)) =
      (Q : ℝ) / 2 * (1 / a) + (Q : ℝ) / 2 * (1 / ((Q - a : ℕ) : ℝ)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ico.mp ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast h1
    have hQa : (0 : ℝ) < (Q : ℝ) - a := by
      have : (a : ℝ) < Q := by exact_mod_cast h2
      linarith
    rw [Nat.cast_sub h2.le]
    have hQ : (Q : ℝ) ≠ 0 := by linarith
    rw [show 1 - (a : ℝ) / Q = (Q - a) / Q by field_simp]
    have := hQa.ne'
    field_simp; ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hrefl : ∑ a ∈ Ico 1 Q, (1 : ℝ) / ((Q - a : ℕ) : ℝ) = ∑ a ∈ Ico 1 Q, (1 : ℝ) / a := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    have := sum_Ico_reflect (fun a : ℕ => (1 : ℝ) / a) 1 (m := Q) (n := Q) (by omega)
    rw [this, show Q + 1 - Q = 1 by omega, show Q + 1 - 1 = Q by omega]
  rw [hrefl]; ring
/-! ### Orthogonality -/

private theorem sum_ee_orth {q x y : ℕ} (hq : 0 < q) (hx : x < q) (hy : y < q) :
    ∑ h ∈ range q, ee (h * ((x : ℝ) - y) / q) = if x = y then (q : ℂ) else 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : ∀ h : ℕ, ee (h * ((x : ℝ) - y) / q) = ee (((x : ℝ) - y) / q) ^ h := by
    intro h; rw [← ee_nat_mul, mul_div_assoc]
  simp only [hpow]
  split_ifs with hxy
  · subst hxy; simp [ee_zero]
  · have hz1 : ee (((x : ℝ) - y) / q) ≠ 1 := by
      intro h
      obtain ⟨m, hm⟩ := ee_eq_one h
      have hm' : ((x : ℝ) - y) = m * q := by rw [← hm]; field_simp
      have hlt : |((x : ℝ) - y)| < q := by
        rw [abs_lt]; constructor
        · have : (x : ℝ) ≥ 0 := by positivity
          have : (y : ℝ) < q := by exact_mod_cast hy
          linarith
        · have : (y : ℝ) ≥ 0 := by positivity
          have : (x : ℝ) < q := by exact_mod_cast hx
          linarith
      rw [hm', abs_mul, abs_of_pos hqR] at hlt
      have hm0 : |(m : ℝ)| < 1 := by
        by_contra hc; push Not at hc; nlinarith
      have : m = 0 := by
        rw [← Int.cast_abs] at hm0
        have : |m| < 1 := by exact_mod_cast hm0
        have := abs_lt.mp this; omega
      rw [this] at hm'; simp at hm'
      exact hxy (by exact_mod_cast sub_eq_zero.mp hm')
    rw [geom_sum_eq hz1, ← ee_nat_mul,
      show (q : ℝ) * (((x : ℝ) - y) / q) = ((((x : ℤ) - y) : ℤ) : ℝ) by
        push_cast; field_simp,
      ee_intCast, sub_self, zero_div]
/-! ### Residue classes and the powers of two -/

private theorem sum_range_residue (g : ℕ → ℂ) {τ : ℕ} (hτ : 0 < τ) (T : ℕ) :
    ∑ n ∈ range T, g n = ∑ t ∈ range τ, ∑ k ∈ range ((T + τ - 1 - t) / τ), g (t + τ * k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun n _ => ⟨n % τ, n / τ⟩) (fun p _ => p.1 + τ * p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_sigma, mem_range] at hn ⊢
    refine ⟨Nat.mod_lt _ hτ, ?_⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hτ]
    have h := Nat.mod_add_div n τ
    have hm := Nat.mod_lt n hτ
    generalize n % τ = a at h hm ⊢
    generalize n / τ = d at h ⊢
    have : (d + 1) * τ = τ * d + τ := by ring
    omega
  · rintro ⟨t, k⟩ hp
    simp only [mem_sigma, mem_range] at hp ⊢
    obtain ⟨ht, hk⟩ := hp
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hτ] at hk
    have : (k + 1) * τ = τ * k + τ := by ring
    omega
  · intro n _
    exact Nat.mod_add_div n τ
  · rintro ⟨t, k⟩ hp
    simp only [mem_sigma, mem_range] at hp
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.add_mul_div_left _ _ hτ,
      Nat.div_eq_of_lt hp.1, zero_add]
  · intro n _
    simp only [Nat.mod_add_div]
private theorem sum_pow_mod {m : ℕ} (hm : 1 ≤ m) {M : Type*} [AddCommMonoid M] (F : ℕ → M)
    (s : ℕ) :
    ∑ n ∈ Ico s (s + 2 * 3 ^ (m - 1)), F (2 ^ n % 3 ^ m) =
      ∑ x ∈ (range (3 ^ m)).filter (Nat.Coprime 3), F x := by
  set P := 2 * 3 ^ (m - 1)
  set f : ℕ → ℕ := fun n => 2 ^ n % 3 ^ m
  have hinj : Set.InjOn f (Ico s (s + P)) := by
    intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    have h1 : ((2 ^ a : ℕ) : ZMod (3 ^ m)) = ((2 ^ b : ℕ) : ZMod (3 ^ m)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hab
    push_cast at h1
    have hfin : IsOfFinOrder (2 : ZMod (3 ^ m)) := by
      apply orderOf_pos_iff.mp; rw [orderOf_two_zmod hm]; positivity
    rw [hfin.pow_eq_pow_iff_modEq, orderOf_two_zmod hm] at h1
    have h2 : a - s + s ≡ b - s + s [MOD P] := by
      rw [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1]; exact h1
    have := (Nat.ModEq.add_right_cancel' s h2).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have hsub : (Ico s (s + P)).image f ⊆ (range (3 ^ m)).filter (Nat.Coprime 3) := by
    intro x hx
    simp only [mem_image] at hx
    obtain ⟨n, -, rfl⟩ := hx
    simp only [mem_filter, mem_range, f]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hc : Nat.Coprime (3 ^ m) (2 ^ n) := Nat.Coprime.pow _ _ (by norm_num)
    have : Nat.Coprime (3 ^ m) (2 ^ n % 3 ^ m) := by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc
    exact (Nat.coprime_pow_left_iff (by omega) _ _).mp this
  have hcardU : ((range (3 ^ m)).filter (Nat.Coprime 3)).card = P := by
    show _ = 2 * 3 ^ (m - 1)
    rw [← totient_three_pow hm, Nat.totient]
    congr 1; ext x; simp only [mem_filter, mem_range]
    rw [Nat.coprime_pow_left_iff (by omega)]
  have heq : (Ico s (s + P)).image f = (range (3 ^ m)).filter (Nat.Coprime 3) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hinj, hcardU, Nat.card_Ico]; omega
  rw [← heq, sum_image hinj]
private theorem sum_pow_mod_mul {m : ℕ} (hm : 1 ≤ m) {M : Type*} [AddCommMonoid M] (F : ℕ → M)
    (s c : ℕ) :
    ∑ n ∈ Ico s (s + c * (2 * 3 ^ (m - 1))), F (2 ^ n % 3 ^ m) =
      c • ∑ x ∈ (range (3 ^ m)).filter (Nat.Coprime 3), F x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← sum_Ico_consecutive _ (Nat.le_add_right s (c * (2 * 3 ^ (m - 1))))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ c)) s), ih, succ_nsmul,
      show s + (c + 1) * (2 * 3 ^ (m - 1)) = s + c * (2 * 3 ^ (m - 1)) + 2 * 3 ^ (m - 1) by ring,
      sum_pow_mod hm]
private theorem two_pow_tau {i : ℕ} (hi : 1 ≤ i) :
    ∃ u, ¬ 3 ∣ u ∧ 2 ^ (2 * 3 ^ (i - 1)) = 1 + 3 ^ i * u := by
  have h1 : 1 ≤ 2 ^ (2 * 3 ^ (i - 1)) := Nat.one_le_two_pow
  have hdvd : 3 ^ i ∣ 2 ^ (2 * 3 ^ (i - 1)) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [← orderOf_two_zmod hi, pow_orderOf_eq_one, sub_self]
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, ?_, by omega⟩
  rintro ⟨c, rfl⟩
  have h2 : 3 ^ (i + 1) ∣ 2 ^ (2 * 3 ^ (i - 1)) - 1 := ⟨c, by rw [hu, pow_succ]; ring⟩
  have h3 : (2 : ZMod (3 ^ (i + 1))) ^ (2 * 3 ^ (i - 1)) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rw [Nat.cast_sub h1] at this; push_cast at this
    exact sub_eq_zero.mp this
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [orderOf_two_zmod (by omega), Nat.add_sub_cancel] at h4
  have h5 : 3 ^ i ≤ 3 ^ (i - 1) := by
    have := Nat.le_of_dvd (by positivity) h4
    omega
  have : 3 ^ (i - 1) < 3 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega
private theorem one_add_pow_eq (a k : ℕ) : ∃ M, (1 + a) ^ k = 1 + k * a + a ^ 2 * M := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨k + M + M * a, by rw [pow_succ, hM]; push_cast; ring⟩
/-! ### Lemma A2: incomplete sums -/

private theorem norm_sum_ee_le {j v H' : ℕ} (hj : 2 ≤ j) (hv : v < j - (j + 1) / 2)
    (hH : ¬ 3 ∣ H') (s T : ℕ) :
    ‖∑ n ∈ Ico s (s + T), ee (((3 ^ v * H' : ℕ) : ℝ) * 2 ^ n / 3 ^ j)‖ ≤
      3 ^ ((j + 1) / 2) * (1 + j * Real.log 3) := by
  set i := (j + 1) / 2 with hi
  have hi1 : 1 ≤ i := by omega
  set m := j - i - v with hm
  have hm1 : 1 ≤ m := by omega
  have hmi : m ≤ i := by omega
  set Q := 3 ^ m with hQ
  have hQ0 : 0 < Q := by positivity
  have hQR : (0 : ℝ) < (Q : ℕ) := by exact_mod_cast hQ0
  set τ := 2 * 3 ^ (i - 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτQ : τ = 3 ^ (i - m) * (2 * 3 ^ (m - 1)) := by
    rw [hτ, mul_left_comm, ← pow_add]; congr 2; omega
  obtain ⟨u, hu3, hu⟩ := two_pow_tau hi1
  set c : ℕ → ℕ := fun t => H' * 2 ^ (s + t) * u with hc
  have hc3 : ∀ t, ¬ 3 ∣ c t := by
    intro t h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · exact hH h
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
    · exact hu3 h
  have hcQ : ∀ t, c t % Q ≠ 0 := by
    intro t h
    exact hc3 t ((dvd_pow_self 3 (by omega : m ≠ 0)).trans (Nat.dvd_of_mod_eq_zero h))
  -- linearization along a residue class modulo `τ`
  have hlin : ∀ t k : ℕ, ee (((3 ^ v * H' : ℕ) : ℝ) * 2 ^ (s + (t + τ * k)) / 3 ^ j) =
      ee (((3 ^ v * H' : ℕ) : ℝ) * 2 ^ (s + t) / 3 ^ j) * ee ((c t : ℝ) / (Q : ℕ)) ^ k := by
    intro t k
    obtain ⟨M, hM⟩ := one_add_pow_eq (3 ^ i * u) k
    have hpow : (2 : ℝ) ^ (s + (t + τ * k)) =
        2 ^ (s + t) * (1 + k * (3 ^ i * u) + (3 ^ i * u) ^ 2 * M) := by
      have : 2 ^ (s + (t + τ * k)) = 2 ^ (s + t) * (1 + k * (3 ^ i * u) + (3 ^ i * u) ^ 2 * M) := by
        rw [← hM, ← hu, ← pow_mul, ← pow_add]; congr 1; ring
      exact_mod_cast this
    rw [hpow, ← ee_nat_mul, ← ee_add]
    have hsplit : ((3 ^ v * H' : ℕ) : ℝ) *
          (2 ^ (s + t) * (1 + k * (3 ^ i * u) + (3 ^ i * u) ^ 2 * M)) / 3 ^ j =
        ((3 ^ v * H' : ℕ) : ℝ) * 2 ^ (s + t) / 3 ^ j + k * ((c t : ℝ) / (Q : ℕ)) +
          (((H' * 2 ^ (s + t) * u ^ 2 * M * 3 ^ (i - m) : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      simp only [hc, hQ]
      push_cast
      have h3i : (3 : ℝ) ^ i = 3 ^ (i - m) * 3 ^ m := by rw [← pow_add]; congr 1; omega
      have h3j : (3 : ℝ) ^ j = 3 ^ v * 3 ^ (i - m) * (3 ^ m) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [h3i, h3j]
      field_simp
    rw [hsplit, ee_add_int]
  -- decompose the interval into residue classes
  rw [sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  rw [sum_range_residue (fun n => ee (((3 ^ v * H' : ℕ) : ℝ) * 2 ^ (s + n) / 3 ^ j)) hτ0 T]
  simp only [hlin, ← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  set G : ℕ → ℝ := fun a => 1 / (2 * ((a : ℝ) / (Q : ℕ)) * (1 - a / (Q : ℕ))) with hG
  have hclass : ∀ t ∈ range τ, ‖ee (((3 ^ v * H' : ℕ) : ℝ) * 2 ^ (s + t) / 3 ^ j) *
      ∑ k ∈ range ((T + τ - 1 - t) / τ), ee ((c t : ℝ) / (Q : ℕ)) ^ k‖ ≤ G (c t % Q) := by
    intro t _
    rw [norm_mul, norm_ee, one_mul]
    have hfr : Int.fract ((c t : ℝ) / (Q : ℕ)) = ((c t % Q : ℕ) : ℝ) / (Q : ℕ) :=
      Int.fract_div_natCast_eq_div_natCast_mod
    have := norm_geom_ee_le ((c t : ℝ) / (Q : ℕ)) (by
      rw [hfr]; have : (0 : ℝ) < ((c t % Q : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hcQ t)
      positivity) ((T + τ - 1 - t) / τ)
    rw [hfr] at this
    exact this
  refine (sum_le_sum hclass).trans ?_
  -- equidistribution of the classes
  set F : ℕ → ℝ := fun y => G (H' * u * y % Q) with hF
  have hGF : ∀ t, G (c t % Q) = F (2 ^ (s + t) % Q) := by
    intro t
    simp only [hF, hc]
    congr 1
    have : H' * u * (2 ^ (s + t) % Q) % Q = H' * u * 2 ^ (s + t) % Q := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [this]; ring_nf
  simp only [hGF]
  have hre := sum_Ico_eq_sum_range (fun n => F (2 ^ n % Q)) s (s + τ)
  simp only [add_tsub_cancel_left] at hre
  rw [← hre, hτQ, sum_pow_mod_mul hm1, nsmul_eq_mul]
  have hcop : Nat.Coprime 3 (H' * u) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h => by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · exact hH h
      · exact hu3 h
  have hcopQ : Nat.Coprime Q (H' * u) := Nat.Coprime.pow_left m hcop
  have hGnn : ∀ a ∈ Ico 1 Q, 0 ≤ G a := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ico.mp ha
    have h0 : (0 : ℝ) < (a : ℝ) / (Q : ℕ) := by
      have : (0 : ℝ) < a := by exact_mod_cast h1
      positivity
    have h1' : (a : ℝ) / (Q : ℕ) < 1 := by
      rw [div_lt_one hQR]; exact_mod_cast h2
    have : 0 < 2 * ((a : ℝ) / (Q : ℕ)) * (1 - a / (Q : ℕ)) := by nlinarith
    simp only [hG]; positivity
  set φ : ℕ → ℕ := fun x => H' * u * x % Q with hφ
  have hinj : Set.InjOn φ ((range (3 ^ m)).filter (Nat.Coprime 3)) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    have h1 : H' * u * x ≡ H' * u * y [MOD Q] := hxy
    have h2 := Nat.ModEq.cancel_left_of_coprime hcopQ h1
    exact h2.eq_of_lt_of_lt hx.1 hy.1
  have hsub : ((range (3 ^ m)).filter (Nat.Coprime 3)).image φ ⊆ Ico 1 Q := by
    intro a ha
    simp only [mem_image, mem_filter, mem_range] at ha
    obtain ⟨x, ⟨hx, hx3⟩, rfl⟩ := ha
    simp only [mem_Ico, hφ]
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hQ0⟩
    have h3 : 3 ∣ H' * u * x :=
      (dvd_pow_self 3 (by omega : m ≠ 0)).trans (Nat.dvd_of_mod_eq_zero h0)
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop h
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hx3 h
  have himg : ∑ x ∈ (range (3 ^ m)).filter (Nat.Coprime 3), F x ≤ ∑ a ∈ Ico 1 Q, G a := by
    have : ∑ x ∈ (range (3 ^ m)).filter (Nat.Coprime 3), F x =
        ∑ a ∈ ((range (3 ^ m)).filter (Nat.Coprime 3)).image φ, G a := by
      rw [sum_image hinj]
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hGnn a ha
  have hGsum : ∑ a ∈ Ico 1 Q, G a ≤ (Q : ℝ) * (1 + j * Real.log 3) := by
    simp only [hG]
    rw [sum_geomBound]
    refine mul_le_mul_of_nonneg_left ((sum_inv_Ico_le Q).trans ?_) (by positivity)
    rw [hQ]; push_cast; rw [Real.log_pow]
    have : (m : ℝ) ≤ j := by exact_mod_cast (by omega : m ≤ j)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    nlinarith
  have h3im : ((3 ^ (i - m) : ℕ) : ℝ) * (Q : ℕ) = 3 ^ i := by
    rw [hQ]; push_cast; rw [← pow_add]; congr 1; omega
  calc ((3 ^ (i - m) : ℕ) : ℝ) * ∑ x ∈ (range (3 ^ m)).filter (Nat.Coprime 3), F x
      ≤ ((3 ^ (i - m) : ℕ) : ℝ) * ((Q : ℝ) * (1 + j * Real.log 3)) :=
        mul_le_mul_of_nonneg_left (himg.trans hGsum) (by positivity)
    _ = 3 ^ i * (1 + j * Real.log 3) := by rw [← mul_assoc, h3im]
/-! ### The Fourier coefficients of a block -/

private theorem sum_block_ee_eq_zero {j r h : ℕ} (hr : r ≤ j) (h3 : 3 ^ r ∣ h) (hh0 : 0 < h)
    (hhq : h < 3 ^ j) (a : ℕ) :
    ∑ y ∈ Ico a (a + 3 ^ (j - r)), ee (-((h : ℝ) * y) / 3 ^ j) = 0 := by
  rw [sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  have hsplit : ∀ t : ℕ, ee (-((h : ℝ) * ((a + t : ℕ) : ℝ)) / 3 ^ j) =
      ee (-((h : ℝ) * a) / 3 ^ j) * ee (-(h : ℝ) / 3 ^ j) ^ t := by
    intro t
    rw [← ee_nat_mul, ← ee_add]; congr 1; push_cast; ring
  simp only [hsplit, ← mul_sum]
  have hz1 : ee (-(h : ℝ) / 3 ^ j) ≠ 1 := by
    intro hz
    obtain ⟨m, hm⟩ := ee_eq_one hz
    have h3j : (0 : ℝ) < 3 ^ j := by positivity
    have hm' : (h : ℝ) = -m * 3 ^ j := by
      have := hm; field_simp at this; linarith
    have hhR : (h : ℝ) < 3 ^ j := by exact_mod_cast hhq
    have hh0R : (0 : ℝ) < h := by exact_mod_cast hh0
    have h1 : (0 : ℝ) < -m := by
      by_contra hc; push Not at hc; nlinarith
    have h2 : -(m : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : (0 : ℤ) < -m := by exact_mod_cast h1
    have : -m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [geom_sum_eq hz1, ← ee_nat_mul]
  obtain ⟨c, rfl⟩ := h3
  rw [show ((3 ^ (j - r) : ℕ) : ℝ) * (-((3 ^ r * c : ℕ) : ℝ) / 3 ^ j) = ((-(c : ℤ) : ℤ) : ℝ) by
    push_cast
    rw [show (3 : ℝ) ^ j = 3 ^ (j - r) * 3 ^ r by rw [← pow_add, Nat.sub_add_cancel hr]]
    field_simp,
    ee_intCast, sub_self, zero_div, mul_zero]
private theorem norm_sum_block_ee_le {q h : ℕ} (hh0 : 0 < h) (hhq : h < q) (a L : ℕ) :
    ‖∑ y ∈ Ico a (a + L), ee (-((h : ℝ) * y) / q)‖ ≤
      1 / (2 * ((h : ℝ) / q) * (1 - h / q)) := by
  rw [sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  have hsplit : ∀ t : ℕ, ee (-((h : ℝ) * ((a + t : ℕ) : ℝ)) / q) =
      ee (-((h : ℝ) * a) / q) * ee (-(h : ℝ) / q) ^ t := by
    intro t
    rw [← ee_nat_mul, ← ee_add]; congr 1; push_cast; ring
  simp only [hsplit, ← mul_sum, norm_mul, norm_ee, one_mul]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (hh0.trans hhq)
  have hx0 : (0 : ℝ) < h / q := by positivity
  have hx1 : (h : ℝ) / q < 1 := by rw [div_lt_one hq0]; exact_mod_cast hhq
  have hfr : Int.fract ((h : ℝ) / q) = h / q := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  have hfr' : Int.fract (-(h : ℝ) / q) = 1 - h / q := by
    rw [neg_div, Int.fract_neg (by rw [hfr]; exact hx0.ne'), hfr]
  have := norm_geom_ee_le (-(h : ℝ) / q) (by rw [hfr']; linarith) L
  rw [hfr'] at this
  convert this using 2; ring
/-- **Theorem A (bottom strip).**  Over `T` consecutive exponents the count of
a word of length `1 ≤ r < j` is `T / 3^r` up to `3^⌈j/2⌉ (1 + j log 3)^2`.
Here `(j + 1) / 2` is the natural-number ceiling of `j / 2`. -/
theorem abs_stripWord_card_sub_le {j r : ℕ} (hj : 2 ≤ j) (hr1 : 1 ≤ r) (hr : r < j)
    {w : ℕ} (hw : w < 3 ^ r) (s T : ℕ) :
    |(((Finset.Ico s (s + T)).filter fun n => stripWord n j r = w).card : ℝ) - (T : ℝ) / 3 ^ r|
      ≤ 3 ^ ((j + 1) / 2) * (1 + j * Real.log 3) ^ 2 := by
  set i := (j + 1) / 2 with hi
  have hlog3 : (1 / 4 : ℝ) ≤ Real.log 3 := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hj1 : (1 : ℝ) + j * Real.log 3 ≥ 3 / 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  by_cases hbig : j - i < r
  · -- large `r`: the period bound already suffices
    refine (abs_stripWord_card_sub_le_period hr hw s T).trans ?_
    have h1 : (3 : ℝ) ^ (j - 1 - r) ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ≤ (1 + j * Real.log 3) ^ 2 := by nlinarith
    have h3 : (0 : ℝ) ≤ 3 ^ (j - 1 - r) := by positivity
    nlinarith
  push Not at hbig
  set q := 3 ^ j with hqdef
  set L := 3 ^ (j - r) with hLdef
  have hqL : q = 3 ^ r * L := by rw [hqdef, hLdef, ← pow_add, Nat.add_sub_cancel' hr.le]
  have hq0 : 0 < q := by positivity
  have hL0 : 0 < L := by positivity
  have hwL : w * L + L ≤ q := by rw [hqL]; nlinarith
  set X : ℕ → ℕ := fun n => 2 ^ n % q with hX
  set A : ℕ → ℂ := fun h => ∑ y ∈ Ico (w * L) (w * L + L), ee (-((h : ℝ) * y) / 3 ^ j) with hA
  set S : ℕ → ℂ := fun h => ∑ n ∈ Ico s (s + T), ee ((h : ℝ) * 2 ^ n / 3 ^ j) with hS
  have hqR : ((q : ℕ) : ℝ) = (3 : ℝ) ^ j := by rw [hqdef]; push_cast; rfl
  -- the word condition is membership of the residue in a block
  have hword : ∀ n, stripWord n j r = w ↔ X n ∈ Ico (w * L) (w * L + L) := by
    intro n
    simp only [stripWord, mem_Ico, X, hqdef, hLdef]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [← hx]; exact Nat.div_mul_le_self _ _
      · have := Nat.lt_div_mul_add (a := 2 ^ n % 3 ^ j) (b := 3 ^ (j - r)) (by positivity); rw [hx] at this; exact this
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith))
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1
  -- the residue of `2^n` may replace `2^n` inside the character
  have hXee : ∀ (h : ℕ) (n : ℕ), ee ((h : ℝ) * (X n : ℕ) / 3 ^ j) = ee ((h : ℝ) * 2 ^ n / 3 ^ j) := by
    intro h n
    have hdm : (2 : ℝ) ^ n = ((X n : ℕ) : ℝ) + q * ((2 ^ n / q : ℕ) : ℝ) := by
      have := Nat.mod_add_div (2 ^ n) q
      have := congrArg (fun z : ℕ => (z : ℝ)) this
      push_cast at this; simp only [X]; push_cast; linarith
    rw [hdm, hqR, mul_add, add_div,
      show (h : ℝ) * (3 ^ j * ((2 ^ n / q : ℕ) : ℝ)) / 3 ^ j = ((h * (2 ^ n / q) : ℕ) : ℤ) by
        rw [Int.cast_natCast, Nat.cast_mul]; field_simp,
      ee_add_int]
  -- Fourier expansion of the count
  have hcount : ((((Ico s (s + T)).filter fun n => stripWord n j r = w).card : ℝ) : ℂ) =
      (1 / (q : ℂ)) * ∑ h ∈ range q, A h * S h := by
    push_cast
    rw [Finset.natCast_card_filter]
    have hstep : ∀ n ∈ Ico s (s + T), (if stripWord n j r = w then (1 : ℂ) else 0) =
        ∑ y ∈ Ico (w * L) (w * L + L), (1 / (q : ℂ)) * ∑ h ∈ range q,
          ee ((h : ℝ) * 2 ^ n / 3 ^ j) * ee (-((h : ℝ) * y) / 3 ^ j) := by
      intro n _
      have hXq : X n < q := Nat.mod_lt _ hq0
      rw [show (if stripWord n j r = w then (1 : ℂ) else 0) =
          ∑ y ∈ Ico (w * L) (w * L + L), if X n = y then (1 : ℂ) else 0 by
        rw [Finset.sum_ite_eq]; simp only [hword]]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyq : y < q := (mem_Ico.mp hy).2.trans_le hwL
      have horth := sum_ee_orth hq0 hXq hyq
      have hsplit : ∀ h ∈ range q, ee ((h : ℝ) * 2 ^ n / 3 ^ j) * ee (-((h : ℝ) * y) / 3 ^ j) =
          ee (h * (((X n : ℕ) : ℝ) - y) / q) := by
        intro h _
        rw [← hXee, ← ee_add, hqR]; congr 1; ring
      have hc := Finset.sum_congr (rfl : range q = range q) hsplit
      rw [hc, horth]
      split_ifs <;> simp [hq0.ne']
    rw [Finset.sum_congr rfl hstep]
    simp only [hA, hS, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ n ∈ Ico s (s + T), ∑ h ∈ range q, ∑ y ∈ Ico (w * L) (w * L + L),
          1 / (q : ℂ) * (ee ((h : ℝ) * 2 ^ n / 3 ^ j) * ee (-((h : ℝ) * y) / 3 ^ j)) :=
          Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ h ∈ range q, ∑ n ∈ Ico s (s + T), ∑ y ∈ Ico (w * L) (w * L + L),
          1 / (q : ℂ) * (ee ((h : ℝ) * 2 ^ n / 3 ^ j) * ee (-((h : ℝ) * y) / 3 ^ j)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun y _ => by ring
  -- the zero frequency
  have hA0 : A 0 = L := by simp [hA, ee_zero]
  have hS0 : S 0 = T := by simp [hS, ee_zero]
  have hsplit0 : ∑ h ∈ range q, A h * S h = A 0 * S 0 + ∑ h ∈ Ico 1 q, A h * S h := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq0]
  have hmain : ((((Ico s (s + T)).filter fun n => stripWord n j r = w).card : ℝ) - T / 3 ^ r
      : ℂ) = (1 / (q : ℂ)) * ∑ h ∈ Ico 1 q, A h * S h := by
    rw [hcount, hsplit0, hA0, hS0, mul_add]
    have : (1 / (q : ℂ)) * ((L : ℂ) * T) = (T : ℂ) / 3 ^ r := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
      rw [hqL]; push_cast; field_simp
    rw [this]; push_cast; ring
  -- per-frequency bounds
  set B : ℝ := 3 ^ i * (1 + j * Real.log 3) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ h ∈ Ico 1 q, ‖A h * S h‖ ≤
      1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ))) * B := by
    intro h hh
    obtain ⟨hh1, hhq⟩ := mem_Ico.mp hh
    have hβ0 : 0 ≤ 1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ))) := by
      have : (h : ℝ) / (q : ℕ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hq0)]; exact_mod_cast hhq
      have : (0 : ℝ) < h / (q : ℕ) := by positivity
      positivity
    rw [norm_mul]
    by_cases h3 : 3 ^ r ∣ h
    · have : A h = 0 := sum_block_ee_eq_zero hr.le h3 hh1 hhq (w * L)
      rw [this, norm_zero, zero_mul]; positivity
    · have hAb : ‖A h‖ ≤ 1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ))) := by
        have := norm_sum_block_ee_le (q := q) hh1 hhq (w * L) L
        simp only [hA]; rw [← hqR]; exact this
      obtain ⟨v, H', hH', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : h ≠ 0) 3 (by norm_num)
      have hvr : v < r := by
        by_contra hc; push Not at hc
        exact h3 (Dvd.dvd.mul_right (pow_dvd_pow 3 hc) _)
      have hSb : ‖S (3 ^ v * H')‖ ≤ B := by
        have := norm_sum_ee_le hj (by omega : v < j - (j + 1) / 2) hH' s T
        simp only [hS]; exact this
      exact mul_le_mul hAb hSb (norm_nonneg _) hβ0
  have hsum : ∑ h ∈ Ico 1 q, 1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ))) ≤
      (q : ℝ) * (1 + j * Real.log 3) := by
    rw [sum_geomBound]
    have := sum_inv_Ico_le q
    rw [hqR, Real.log_pow] at this
    rw [hqR]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
  -- assemble
  have hreal : |(((Ico s (s + T)).filter fun n => stripWord n j r = w).card : ℝ) - T / 3 ^ r| =
      ‖(1 / (q : ℂ)) * ∑ h ∈ Ico 1 q, A h * S h‖ := by
    rw [← hmain, ← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  rw [hreal, norm_mul]
  have hq0R : (0 : ℝ) < (q : ℕ) := by exact_mod_cast hq0
  calc ‖(1 / (q : ℂ))‖ * ‖∑ h ∈ Ico 1 q, A h * S h‖
      ≤ (1 / (q : ℝ)) * ∑ h ∈ Ico 1 q, 1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ))) * B := by
        rw [show ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) by simp]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hterm))
          (by positivity)
    _ = (1 / (q : ℝ)) * (∑ h ∈ Ico 1 q, 1 / (2 * ((h : ℝ) / (q : ℕ)) * (1 - h / (q : ℕ)))) * B := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (1 / (q : ℝ)) * ((q : ℝ) * (1 + j * Real.log 3)) * B := by
        gcongr
    _ = 3 ^ i * (1 + j * Real.log 3) ^ 2 := by
        rw [hB]; field_simp


/-- The ternary sites of the powers of two through row `N` in columns
`j ≤ ε * N`, with points in `E`. -/
noncomputable def stripSites (ε : ℝ) (N : ℕ) (E : Set ℚ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N E).filter fun p => (p.2 : ℝ) ≤ ε * N

/-- Exponential decay of the most frequent word on the bottom strip of height
`ε * N`, in the form of `SiteWordDecay`.  Open.  It is of interest for
`0 < ε`; for `ε ≤ 0` the strip is empty and the statement holds trivially. -/
def StripWordDecay (ε : ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3 ^ k → ∀ᶠ N : ℕ in atTop,
    ((stripSites ε N (Set.Ico ((m : ℚ) / 3 ^ k) (((m : ℚ) + 1) / 3 ^ k))).card : ℝ) ≤
      C * ρ ^ k * (stripSites ε N Set.univ).card

/-- Power decay, on average over the frequencies `1 ≤ h ≤ H`, of the
normalized exponential sums of the bottom strip of height `ε * N`.  Open.
The constant absorbs the passage from a limsup to an eventual bound.  No
single frequency is required to cancel.  Meant for `0 < ε` and `0 < η`.

The average runs over `1 ≤ h ≤ H` and leaves out the zero frequency, whose
normalized sum is `1`.  A consequence that puts the zero frequency back (a
Fejér-kernel bound on arcs of length `1 / (H + 1)`, say) picks up a term of
size `1 / H`, so it holds with exponent `min η 1`, not `η`. -/
def StripFourierDecay (ε η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
    (∑ h ∈ Finset.Icc 1 H,
        ‖∑ p ∈ stripSites ε N Set.univ,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((point 2 3 p.1 p.2 : ℚ) : ℂ))‖) / H
      ≤ C * (H : ℝ) ^ (-η) * (stripSites ε N Set.univ).card

end NormalNumbers.ConjecturePoolDigits
