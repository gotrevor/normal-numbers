/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolStripTransfer
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Multiplicity
import NormalNumbers.StonehamArith
import NormalNumbers.UniformPMF
import NormalNumbers.PadicValNatBridge

/-!
# Theorem M: almost every 3-adic twist of the ternary triangle of the powers of two

Paper: `docs/conjecture-pool/strips.md`, Part E1.

For a natural number `c` (standing for a 3-adic unit through its residue modulo a large
power of 3), the **twisted site** `(n, j)` carries the point `twistPoint c n j`.  It reads the
digits `j-1, …, 0` of `c·2^n` in base 3.  The site mask is the powers' own:
`sites 2 3 N E` for `E = univ`, so it does not depend on the twist.  `c = 1` gives the
repo's `point 2 3 n j` (`twistPoint_one`).

* (a) `twist_second_moment`: averaged over the units modulo `3^J`, `|S|²` is at most
  `((v₃ h)² + 1)·N² + |R|`.  It is a finite statement, from three ingredients:
  * `re_sum_unitReps_exp_le`: a Ramanujan sum over units is at most its value at a multiple;
  * `cross_column_le_val`: the cross-column pairs vanish except in low columns;
  * `two_mul_three_pow_dvd_sub`: 2 has order `2·3^(k-1)` modulo `3^k`;
  * `card_congr_pairs_le`: counting pairs in one congruence class.
* (b) `ae_twist_weyl`: for almost every digit sequence (with a nonzero units digit), the
  normalized Weyl sums of every fixed region of quadratic size tend to 0.  The ingredients are
  (a), Chebyshev and Borel–Cantelli.  The measure is the product of uniform measures on `Fin 3`
  (`digitMeasure`); see the note on `digitMeasure` for why this one.  The passage to interval
  frequencies uses Weyl's criterion for triangular arrays, recorded as the named hypothesis
  `WeylCriterionArrays` because Mathlib has no Weyl criterion.
* (c) `LowDigitNormality`, the share-free node of strips.md E5.  Its proved rung
  `lowDigitNormality_of_columnCellBound` takes Theorem A as the hypothesis `ColumnCellBound`.
  Theorem A is proved as `abs_stripWord_card_sub_le` in `ConjecturePoolStrips.lean`,
  and is not re-proved here.

The second moment is an RMS upper bound.  It asserts no matching lower bound and no
typical-size asymptotic.  The a.e. statements are per fixed region family, or per countably many
(`ae_twist_weyl_countable`).
-/

namespace NormalNumbers.ConjecturePoolDigits

namespace Twist

open Finset Filter MeasureTheory StripTransfer

/-! ## Definitions -/

/-- The twisted point of site `(n, j)`: digits `j-1, …, 0` of `c * 2^n` in base 3. -/
def twistPoint (c n j : ℕ) : ℚ := ((c * 2 ^ n % 3 ^ j : ℕ) : ℚ) / 3 ^ j

/-- `e(h x) = exp(2πi h x)`. -/
noncomputable def eh (h : ℤ) (x : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ))

/-- The exponential sum of the twisted points over a finite set of sites. -/
noncomputable def twistSum (c : ℕ) (h : ℤ) (R : Finset (ℕ × ℕ)) : ℂ :=
  ∑ p ∈ R, eh h (twistPoint c p.1 p.2)

/-- Representatives `0 ≤ c < 3^J` of the units modulo `3^J`. -/
def unitReps (J : ℕ) : Finset ℕ := (range (3 ^ J)).filter fun c => ¬ 3 ∣ c

/-! ## The untwisted case -/

/-- The twist `c = 1` is the triangle of the powers of two. -/
theorem twistPoint_one (n j : ℕ) : twistPoint 1 n j = point 2 3 n j := by
  unfold twistPoint point
  rw [one_mul]
  have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℚ) (m := 2 ^ n) (n := 3 ^ j)
  push_cast at this
  exact this.symm

/-- Only `c mod 3^J` matters, for columns `j ≤ J`. -/
theorem twistPoint_mod {c n j J : ℕ} (hj : j ≤ J) :
    twistPoint (c % 3 ^ J) n j = twistPoint c n j := by
  unfold twistPoint
  congr 2
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hj), ← Nat.mul_mod]

/-! ## (a) The finite second moment -/

theorem geom_sum_root_of_unity {x : ℂ} {M : ℕ} (hM : x ^ M = 1) (hx : x ≠ 1) :
    ∑ c ∈ range M, x ^ c = 0 := by
  rw [geom_sum_eq hx, hM, sub_self, zero_div]

theorem range_filter_three_dvd {J : ℕ} (hJ : 1 ≤ J) :
    (range (3 ^ J)).filter (fun c => 3 ∣ c) = (range (3 ^ (J - 1))).map ⟨(3 * ·), fun a b h => by simpa using h⟩ := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
  have h3 : 3 ^ J = 3 * 3 ^ (J - 1) := by rw [← pow_succ']; congr 1; omega
  constructor
  · rintro ⟨hc, k, rfl⟩; exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    show 3 * k < 3 ^ J
    omega

/-- **Ramanujan sum over units.**  For `J ≥ 1` and every integer `A`, the real part of
`∑_{c unit mod 3^J} e(cA/3^J)` is at most `φ(3^J)` times the indicator of `3^J ∣ A`.  (The
exact value is `3^J [3^J ∣ A] − 3^(J−1) [3^(J−1) ∣ A]`.) -/
theorem re_sum_unitReps_exp_le {J : ℕ} (hJ : 1 ≤ J) (A : ℤ) :
    (∑ c ∈ unitReps J,
        Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) / (3 : ℂ) ^ J))).re
      ≤ (unitReps J).card * (if (3 : ℤ) ^ J ∣ A then 1 else 0) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((A : ℂ) / (3 : ℂ) ^ J)) with hζ
  have hterm : ∀ c : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) / (3 : ℂ) ^ J))
      = ζ ^ c := by
    intro c; rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have hζ1 : ζ = 1 := by
      rw [hζ, hq, Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      push_cast
      field_simp
    simp [hζ1]
  · rw [mul_zero]
    have hζM : ζ ^ (3 ^ J) = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨A, by push_cast; field_simp⟩
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have : (A : ℂ) = (3 : ℂ) ^ J * n := by
        have h3 : (3 : ℂ) ^ J ≠ 0 := by simp
        field_simp at hn
        linear_combination hn
      exact_mod_cast this
    have hsplit := sum_filter_add_sum_filter_not (range (3 ^ J)) (fun c => 3 ∣ c) (fun c => ζ ^ c)
    rw [geom_sum_root_of_unity hζM hζ1, range_filter_three_dvd hJ, sum_map] at hsplit
    have : ∑ c ∈ unitReps J, ζ ^ c = - ∑ k ∈ range (3 ^ (J - 1)), (ζ ^ 3) ^ k := by
      change ∑ x ∈ range (3 ^ (J - 1)), ζ ^ (3 * x) + _ = 0 at hsplit
      simp only [pow_mul] at hsplit
      rw [unitReps]
      linear_combination hsplit
    rw [this, Complex.neg_re, neg_nonpos]
    by_cases h3 : ζ ^ 3 = 1
    · simp only [h3, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [show ((3 ^ (J - 1) : ℕ) : ℂ) = (((3 ^ (J - 1) : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      positivity
    · have : (ζ ^ 3) ^ (3 ^ (J - 1)) = 1 := by
        rw [← pow_mul, ← pow_succ', show J - 1 + 1 = J by omega, hζM]
      rw [geom_sum_root_of_unity this h3]; simp

theorem not_three_dvd_two_pow (n : ℕ) : ¬ (3:ℤ) ∣ 2 ^ n := by
  intro h
  have := Int.prime_three.dvd_of_dvd_pow h
  omega

theorem val_le_of_dvd {a : ℤ} (ha : a ≠ 0) {J : ℕ} (h : (3:ℤ) ^ J ∣ a) : J ≤ padicValInt 3 a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := (padicValInt_dvd_iff (p := 3) J a).1 (by exact_mod_cast h)
  tauto

theorem val_three_pow_mul {e : ℕ} {X : ℤ} (hX : X ≠ 0) :
    padicValInt 3 (3 ^ e * X) = e + padicValInt 3 X := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValInt.mul (pow_ne_zero _ (by norm_num)) hX]
  congr 1
  have : ((3:ℤ) ^ e) = ((3 ^ e : ℕ) : ℤ) := by push_cast; rfl
  rw [this, padicValInt.of_nat, padicValNat.prime_pow]

theorem eh_twistPoint_eq {J c n j : ℕ} (hj : j ≤ J) (h : ℤ) :
    eh h (twistPoint c n j) = Complex.exp (2 * Real.pi * Complex.I *
      (((c * h * 2 ^ n * 3 ^ (J - j) / 3 ^ J : ℝ)) : ℂ)) := by
  unfold eh twistPoint
  have hd := Nat.div_add_mod (c * 2 ^ n) (3 ^ j)
  generalize c * 2 ^ n / 3 ^ j = q at hd
  generalize c * 2 ^ n % 3 ^ j = r at hd
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(h * q), ?_⟩
  have hdC : ((c : ℂ) * 2 ^ n) = 3 ^ j * (q : ℂ) + (r : ℂ) := by exact_mod_cast hd.symm
  have hJ : (3 : ℂ) ^ J = 3 ^ j * 3 ^ (J - j) := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [hJ]
  have h3 : (3 : ℂ) ^ j ≠ 0 := by simp
  have h3' : (3 : ℂ) ^ (J - j) ≠ 0 := by simp
  field_simp
  linear_combination (-(h : ℂ)) * hdC

theorem exp_mul_conj_exp (a b : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - b)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- Pair expansion: `|twistSum c h R|²` is the real part of the double sum of
`e(h c (2^n 3^(J−j) − 2^n' 3^(J−j')) / 3^J)`, for sites in columns `j ≤ J`. -/
theorem norm_sq_twistSum_eq {J : ℕ} {R : Finset (ℕ × ℕ)} (hR : ∀ p ∈ R, p.2 ≤ J)
    (c : ℕ) (h : ℤ) :
    ‖twistSum c h R‖ ^ 2 = (∑ p ∈ R, ∑ q ∈ R,
      Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) *
        (((h * (2 ^ p.1 * 3 ^ (J - p.2) - 2 ^ q.1 * 3 ^ (J - q.2)) : ℤ) : ℂ)) / (3 : ℂ) ^ J))).re := by
  rw [← Complex.normSq_eq_norm_sq]
  rw [show Complex.normSq (twistSum c h R) = (twistSum c h R * (starRingEnd ℂ) (twistSum c h R)).re
    by rw [Complex.mul_conj, Complex.ofReal_re]]
  rw [twistSum, map_sum, sum_mul_sum]
  congr 1
  apply sum_congr rfl; intro p hp; apply sum_congr rfl; intro q hq
  rw [eh_twistPoint_eq (hR p hp), eh_twistPoint_eq (hR q hq), exp_mul_conj_exp]
  congr 1
  push_cast
  ring

/-- **Cross-column pairs vanish except in low columns.**  If `j < j' ≤ J` and
`3^J ∣ h (2^n 3^(J−j) − 2^n' 3^(J−j'))` with `h ≠ 0`, then `j' ≤ v₃(h)`. -/
theorem cross_column_le_val {h : ℤ} (hh : h ≠ 0) {n n' j j' J : ℕ} (hjj : j < j') (hj'J : j' ≤ J)
    (hd : (3 : ℤ) ^ J ∣ h * (2 ^ n * 3 ^ (J - j) - 2 ^ n' * 3 ^ (J - j'))) :
    j' ≤ padicValInt 3 h := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set X : ℤ := 2 ^ n * 3 ^ (j' - j) - 2 ^ n' with hXdef
  have hX3 : ¬ (3:ℤ) ∣ X := by
    intro h3
    apply not_three_dvd_two_pow n'
    have : (3:ℤ) ∣ 2 ^ n * 3 ^ (j' - j) :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have := dvd_sub this h3
    simpa [hXdef] using this
  have hX0 : X ≠ 0 := fun h0 => hX3 (h0 ▸ dvd_zero 3)
  have heq : (2 ^ n * 3 ^ (J - j) - 2 ^ n' * 3 ^ (J - j') : ℤ) = 3 ^ (J - j') * X := by
    rw [hXdef, show J - j = (J - j') + (j' - j) by omega, pow_add]; ring
  rw [heq] at hd
  have hv := val_le_of_dvd (mul_ne_zero hh (mul_ne_zero (pow_ne_zero _ (by norm_num)) hX0)) hd
  rw [padicValInt.mul hh (mul_ne_zero (pow_ne_zero _ (by norm_num)) hX0), val_three_pow_mul hX0,
    padicValInt.eq_zero_of_not_dvd (p := 3) (z := X) (by exact_mod_cast hX3)] at hv
  omega

/-- **2 has order `2·3^(k−1)` modulo `3^k`**, in divisibility form. -/
theorem two_mul_three_pow_dvd_sub {k a b : ℕ} (hk : 1 ≤ k)
    (h : (3 : ℤ) ^ k ∣ 2 ^ a - 2 ^ b) : (2 * 3 ^ (k - 1) : ℤ) ∣ (a : ℤ) - b := by
  have ho := NormalNumbers.orderOf_twoUnit k hk
  have hz : (NormalNumbers.twoUnit k) ^ a = (NormalNumbers.twoUnit k) ^ b := by
    apply Units.ext
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ a - 2 ^ b) (3 ^ k)).2 (by exact_mod_cast h)
    push_cast at this
    simpa [NormalNumbers.twoUnit] using sub_eq_zero.1 this
  have := pow_eq_pow_iff_modEq.1 hz
  rw [ho] at this
  exact_mod_cast Nat.modEq_iff_dvd.1 this.symm

/-- **Same-column pairs.**  If `v₃(h) < j ≤ J` and `3^J ∣ h·3^(J−j)(2^n − 2^n')`, then
`2·3^(j−v₃(h)−1) ∣ n − n'`. -/
theorem same_column_dvd {h : ℤ} (hh : h ≠ 0) {n n' j J : ℕ} (hvj : padicValInt 3 h < j)
    (hjJ : j ≤ J) (hd : (3 : ℤ) ^ J ∣ h * (2 ^ n * 3 ^ (J - j) - 2 ^ n' * 3 ^ (J - j))) :
    (2 * 3 ^ (j - padicValInt 3 h - 1) : ℤ) ∣ (n : ℤ) - n' := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set D : ℤ := 2 ^ n - 2 ^ n' with hD
  by_cases hD0 : D = 0
  · have : (2:ℤ) ^ n = 2 ^ n' := sub_eq_zero.1 hD0
    have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
    subst this; simp
  have heq : (2 ^ n * 3 ^ (J - j) - 2 ^ n' * 3 ^ (J - j) : ℤ) = 3 ^ (J - j) * D := by
    rw [hD]; ring
  rw [heq] at hd
  have hv := val_le_of_dvd (mul_ne_zero hh (mul_ne_zero (pow_ne_zero _ (by norm_num)) hD0)) hd
  rw [padicValInt.mul hh (mul_ne_zero (pow_ne_zero _ (by norm_num)) hD0), val_three_pow_mul hD0] at hv
  have h3 : (3:ℤ) ^ (j - padicValInt 3 h) ∣ D :=
    (pow_dvd_pow 3 (show j - padicValInt 3 h ≤ padicValInt 3 D by omega)).trans (by exact_mod_cast padicValInt_dvd (p := 3) D)
  exact two_mul_three_pow_dvd_sub (by omega) h3

/-- **Pairs in one congruence class.**  For `A ⊆ [1, N]` and `m ≥ 1`, at most
`|A| (N/m + 1)` ordered pairs of `A` are congruent mod `m`.  The columns may be sparse, so
this uses `N`, not `|A|` (a correction to the paper). -/
theorem card_congr_pairs_le (A : Finset ℕ) {N m : ℕ} (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hm : 1 ≤ m) :
    ((A ×ˢ A).filter fun q => (m : ℤ) ∣ (q.1 : ℤ) - q.2).card ≤ A.card * (N / m + 1) := by
  rw [card_filter, sum_product]
  have hfib : ∀ a ∈ A, (∑ b ∈ A, if (m : ℤ) ∣ (a : ℤ) - b then 1 else 0) ≤ N / m + 1 := by
    intro a _
    rw [← card_filter]
    calc ((A.filter fun b : ℕ => (m : ℤ) ∣ (a : ℤ) - (b : ℤ))).card ≤ (range (N / m + 1)).card := by
          apply card_le_card_of_injOn (fun b => b / m)
          · intro b hb
            simp only [coe_filter, Set.mem_ofPred_eq] at hb
            simp only [coe_range, Set.mem_Iio]
            have := (hA b hb.1).2
            have := Nat.div_le_div_right (c := m) this
            omega
          · intro b hb b' hb' he
            simp only [coe_filter, Set.mem_ofPred_eq] at hb hb'
            have h1 : (m:ℤ) ∣ (b':ℤ) - b := by
              have := dvd_sub hb.2 hb'.2
              rw [show ((a:ℤ) - b - (a - b')) = b' - b by ring] at this; exact this
            have hmod : b % m = b' % m := by
              have := ((Int.modEq_iff_dvd).2 h1)
              exact (Int.natCast_modEq_iff.1 this)
            simp only at he
            rw [← Nat.div_add_mod b m, ← Nat.div_add_mod b' m, he, hmod]
      _ = N / m + 1 := card_range _
  calc _ ≤ ∑ a ∈ A, (N / m + 1) := sum_le_sum hfib
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem sum_div_two_pow_le (K N : ℕ) : ∑ k ∈ range K, N / 2 ^ (k + 1) ≤ N := by
  induction K generalizing N with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ']
    have : ∀ k ∈ range K, N / 2 ^ (k + 1 + 1) = (N / 2) / 2 ^ (k + 1) := by
      intro k _; rw [Nat.div_div_eq_div_mul, pow_succ]; ring_nf
    rw [sum_congr rfl this]
    have := ih (N / 2)
    simp only [zero_add, pow_one]
    omega

theorem sum_div_three_le (v J N : ℕ) :
    ∑ j ∈ Icc (v + 1) J, N / (2 * 3 ^ (j - v - 1)) ≤ N := by
  calc ∑ j ∈ Icc (v + 1) J, N / (2 * 3 ^ (j - v - 1))
      ≤ ∑ j ∈ Icc (v + 1) J, N / 2 ^ (j - v - 1 + 1) := by
        apply sum_le_sum; intro j _
        apply Nat.div_le_div_left _ (by positivity)
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = ∑ k ∈ range (J - v), N / 2 ^ (k + 1) := by
        rw [show J - v = (J + 1) - (v + 1) by omega, ← Finset.Ico_succ_right_eq_Icc, Nat.succ_eq_succ, Nat.succ_eq_add_one,
          sum_Ico_eq_sum_range]
        apply sum_congr rfl; intro k _; congr 3; omega
    _ ≤ N := sum_div_two_pow_le _ _

/-- **The pair count.**  For sites with `1 ≤ n ≤ N` and `1 ≤ j ≤ J`, the ordered pairs whose
phase difference is a multiple of `3^J` number at most `((v₃ h)² + 1) N² + |R|`. -/
theorem card_good_pairs_le {J N : ℕ} {h : ℤ} (hh : h ≠ 0) {R : Finset (ℕ × ℕ)}
    (hR : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ J) :
    ((R ×ˢ R).filter fun pq => (3 : ℤ) ^ J ∣
        h * (2 ^ pq.1.1 * 3 ^ (J - pq.1.2) - 2 ^ pq.2.1 * 3 ^ (J - pq.2.2))).card
      ≤ ((padicValInt 3 h) ^ 2 + 1) * N ^ 2 + R.card := by
  classical
  set v := padicValInt 3 h with hv
  set G := ((R ×ˢ R).filter fun pq => (3 : ℤ) ^ J ∣
        h * (2 ^ pq.1.1 * 3 ^ (J - pq.1.2) - 2 ^ pq.2.1 * 3 ^ (J - pq.2.2)))
  let col : ℕ → Finset (ℕ × ℕ) := fun j => R.filter (·.2 = j)
  let A : ℕ → Finset ℕ := fun j => (col j).image Prod.fst
  let m : ℕ → ℕ := fun j => 2 * 3 ^ (j - v - 1)
  let S : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun j =>
    ((A j ×ˢ A j).filter (fun q => (m j : ℤ) ∣ (q.1 : ℤ) - q.2)).image
      (fun q => ((q.1, j), (q.2, j)))
  let Low := R.filter (·.2 ≤ v)
  have hsub : G ⊆ Low ×ˢ Low ∪ (Icc (v + 1) J).biUnion S := by
    rintro ⟨⟨n, j⟩, ⟨n', j'⟩⟩ hg
    simp only [G, mem_filter, mem_product] at hg
    obtain ⟨⟨hp, hq⟩, hd⟩ := hg
    rw [mem_union]
    by_cases hlow : j ≤ v ∧ j' ≤ v
    · left; simp [Low, mem_product, mem_filter, hp, hq, hlow.1, hlow.2]
    right
    have hjj : j = j' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := cross_column_le_val hh hlt (hR _ hq).2.2.2 hd
        exact hlow ⟨by omega, this⟩
      · have hd' : (3 : ℤ) ^ J ∣ h * (2 ^ n' * 3 ^ (J - j') - 2 ^ n * 3 ^ (J - j)) := by
          have := hd.neg_right
          rw [show -(h * (2 ^ n * 3 ^ (J - j) - 2 ^ n' * 3 ^ (J - j'))) =
            h * (2 ^ n' * 3 ^ (J - j') - 2 ^ n * 3 ^ (J - j)) by ring] at this
          exact this
        have := cross_column_le_val hh hlt (hR _ hp).2.2.2 hd'
        exact hlow ⟨this, by omega⟩
    subst hjj
    have hvj : v < j := by omega
    have hjJ := (hR _ hp).2.2.2
    have hm := same_column_dvd hh hvj hjJ hd
    rw [mem_biUnion]
    refine ⟨j, mem_Icc.2 ⟨hvj, hjJ⟩, ?_⟩
    simp only [S, mem_image, mem_filter, mem_product]
    refine ⟨(n, n'), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact mem_image.2 ⟨(n, j), mem_filter.2 ⟨hp, rfl⟩, rfl⟩
    · exact mem_image.2 ⟨(n', j), mem_filter.2 ⟨hq, rfl⟩, rfl⟩
    · simp only [m]; push_cast; exact hm
  have hA : ∀ j, ∀ a ∈ A j, 1 ≤ a ∧ a ≤ N := by
    intro j a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    exact ⟨(hR p (mem_filter.1 hp).1).1, (hR p (mem_filter.1 hp).1).2.1⟩
  have hAN : ∀ j, (A j).card ≤ N := by
    intro j
    calc (A j).card ≤ (Icc 1 N).card := card_le_card (fun a ha => mem_Icc.2 (hA j a ha))
      _ = N := by simp
  have hLow : Low.card ≤ v * N := by
    calc Low.card ≤ (Icc 1 N ×ˢ Icc 1 v).card := by
          apply card_le_card
          intro p hp
          obtain ⟨hpR, hpv⟩ := mem_filter.1 hp
          have := hR p hpR
          simp only [mem_product, mem_Icc]; omega
      _ = v * N := by simp [mul_comm]
  have hcolsum : ∑ j ∈ Icc (v + 1) J, (A j).card ≤ R.card := by
    calc ∑ j ∈ Icc (v + 1) J, (A j).card ≤ ∑ j ∈ Icc (v + 1) J, (col j).card :=
          sum_le_sum fun j _ => card_image_le
      _ = ((Icc (v + 1) J).biUnion col).card := by
          rw [card_biUnion]
          intro i _ j _ hij
          simp only [col]
          rw [Function.onFun, disjoint_filter]
          intro p _ h1 h2; exact hij (h1.symm.trans h2)
      _ ≤ R.card := card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)
  have hS : ∀ j, (S j).card ≤ (A j).card * (N / m j + 1) := fun j =>
    card_image_le.trans (by
      have := Twist.card_congr_pairs_le (A j) (hA j) (show 1 ≤ m j from Nat.one_le_iff_ne_zero.2 (by simp [m]))
      exact_mod_cast this)
  calc G.card ≤ (Low ×ˢ Low ∪ (Icc (v + 1) J).biUnion S).card := card_le_card hsub
    _ ≤ (Low ×ˢ Low).card + ((Icc (v + 1) J).biUnion S).card := card_union_le _ _
    _ ≤ (v * N) * (v * N) + ∑ j ∈ Icc (v + 1) J, (A j).card * (N / m j + 1) := by
        gcongr
        · rw [card_product]; exact Nat.mul_le_mul hLow hLow
        · exact card_biUnion_le.trans (sum_le_sum fun j _ => hS j)
    _ ≤ (v * N) * (v * N) + (N * N + R.card) := by
        gcongr
        calc ∑ j ∈ Icc (v + 1) J, (A j).card * (N / m j + 1)
            = ∑ j ∈ Icc (v + 1) J, (A j).card * (N / m j) + ∑ j ∈ Icc (v + 1) J, (A j).card := by
              rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
          _ ≤ ∑ j ∈ Icc (v + 1) J, N * (N / m j) + R.card := by
              gcongr with j _
              exact hAN j
          _ ≤ N * N + R.card := by
              rw [← mul_sum]; gcongr; exact sum_div_three_le v J N
    _ = (v ^ 2 + 1) * N ^ 2 + R.card := by ring

/-- **Theorem M (a), the finite second moment.**  Summed over the units `c` modulo `3^J`,
`|∑_R e(h x^c)|²` is at most `φ(3^J)` times `((v₃ h)² + 1) N² + |R|`, for every set `R` of sites
with `1 ≤ n ≤ N` and `1 ≤ j ≤ J`, and every `h ≠ 0`.  An RMS upper bound only. -/
@[blueprint (title := "Theorem M (a): second moment of the twisted triangle's Weyl sums")]
theorem twist_second_moment {J N : ℕ} (hJ : 1 ≤ J) {h : ℤ} (hh : h ≠ 0) {R : Finset (ℕ × ℕ)}
    (hR : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ J) :
    ∑ c ∈ unitReps J, ‖twistSum c h R‖ ^ 2
      ≤ (unitReps J).card * ((((padicValInt 3 h) ^ 2 + 1) * N ^ 2 + R.card : ℕ) : ℝ) := by
  have hRJ : ∀ p ∈ R, p.2 ≤ J := fun p hp => (hR p hp).2.2.2
  simp_rw [norm_sq_twistSum_eq hRJ]
  rw [show (∑ c ∈ unitReps J, (∑ p ∈ R, ∑ q ∈ R, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) *
        (((h * (2 ^ p.1 * 3 ^ (J - p.2) - 2 ^ q.1 * 3 ^ (J - q.2)) : ℤ) : ℂ)) / (3 : ℂ) ^ J))).re)
      = ∑ p ∈ R, ∑ q ∈ R, (∑ c ∈ unitReps J, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) *
        (((h * (2 ^ p.1 * 3 ^ (J - p.2) - 2 ^ q.1 * 3 ^ (J - q.2)) : ℤ) : ℂ)) / (3 : ℂ) ^ J))).re by
    simp only [Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]]
  calc ∑ p ∈ R, ∑ q ∈ R, (∑ c ∈ unitReps J, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) *
        (((h * (2 ^ p.1 * 3 ^ (J - p.2) - 2 ^ q.1 * 3 ^ (J - q.2)) : ℤ) : ℂ)) / (3 : ℂ) ^ J))).re
      ≤ ∑ p ∈ R, ∑ q ∈ R, ((unitReps J).card : ℝ) * (if (3 : ℤ) ^ J ∣
          h * (2 ^ p.1 * 3 ^ (J - p.2) - 2 ^ q.1 * 3 ^ (J - q.2)) then 1 else 0) := by
        gcongr with p _ q _
        exact re_sum_unitReps_exp_le hJ _
    _ = ((unitReps J).card : ℝ) * (((R ×ˢ R).filter fun pq => (3 : ℤ) ^ J ∣
        h * (2 ^ pq.1.1 * 3 ^ (J - pq.1.2) - 2 ^ pq.2.1 * 3 ^ (J - pq.2.2))).card : ℝ) := by
        rw [Finset.card_filter, Finset.sum_product]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact_mod_cast card_good_pairs_le hh hR

/-- Sites of the powers' triangle through row `N` lie in `[1, N] × [1, N]`. -/
theorem sites_bounds {N : ℕ} {E : Set ℚ} {p : ℕ × ℕ} (hp : p ∈ sites 2 3 N E) :
    1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := by
  obtain ⟨n, j⟩ := p
  obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).1 hp
  refine ⟨h1, h2, h3, ?_⟩
  have : 3 ^ j ≤ 3 ^ N := h4.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans
    (Nat.pow_le_pow_left (by norm_num) N))
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

theorem card_le_sq_of_bounds {N J : ℕ} {R : Finset (ℕ × ℕ)}
    (hR : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ J) : R.card ≤ N * J := by
  calc R.card ≤ (Finset.Icc 1 N ×ˢ Finset.Icc 1 J).card := by
        apply Finset.card_le_card
        intro p hp
        have := hR p hp
        simp only [Finset.mem_product, Finset.mem_Icc]; omega
    _ = N * J := by simp

/-- (a) on the triangle: for sites of the powers' triangle through row `N` (so `j < n ≤ N`),
the bound becomes `(v₃ h + 2)² N²` with `J = N`, the form stated in strips.md E1. -/
theorem twist_second_moment_sites {N : ℕ} (hN : 1 ≤ N) {h : ℤ} (hh : h ≠ 0)
    {R : Finset (ℕ × ℕ)} (hR : R ⊆ sites 2 3 N Set.univ) :
    ∑ c ∈ unitReps N, ‖twistSum c h R‖ ^ 2
      ≤ (unitReps N).card * (((padicValInt 3 h + 2) ^ 2 * N ^ 2 : ℕ) : ℝ) := by
  have hR' : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := fun p hp => sites_bounds (hR hp)
  refine (twist_second_moment hN hh hR').trans ?_
  gcongr
  have hc := card_le_sq_of_bounds hR'
  have : ((padicValInt 3 h) ^ 2 + 1) * N ^ 2 + R.card ≤ (padicValInt 3 h + 2) ^ 2 * N ^ 2 := by
    have e : (padicValInt 3 h + 2) ^ 2 * N ^ 2 = ((padicValInt 3 h) ^ 2 + 1) * N ^ 2 + N * N
      + (4 * padicValInt 3 h + 2) * N ^ 2 := by ring
    rw [e]; omega
  exact_mod_cast this

/-! ## (b) Almost every twist -/

/-- The value of the first `J` digits.  Digit `i` has weight `3^i`. -/
def digitVal (d : ℕ → Fin 3) (J : ℕ) : ℕ := ∑ i ∈ range J, (d i : ℕ) * 3 ^ i

/-- The measure on twists: independent uniform ternary digits.  This product measure exists at
the pin (`Measure.infinitePi`), and `lintegral_restrict_infinitePi` integrates a function of
finitely many coordinates.  Haar measure on `ℤ_[3]` would need a `BorelSpace` structure and a
transfer to digits that are not packaged at the pin.  The units are the event `d 0 ≠ 0`. -/
noncomputable def digitMeasure : Measure (ℕ → Fin 3) :=
  Measure.infinitePi fun _ => (uniformPMF (Fin 3)).toMeasure

instance : IsProbabilityMeasure digitMeasure := by
  unfold digitMeasure; infer_instance

/-- Bridge: integrating a function of the first `J` digits is the finite average over
`range (3^J)`. -/
theorem lintegral_digitVal (J : ℕ) (f : ℕ → ENNReal) :
    ∫⁻ d, f (digitVal d J) ∂digitMeasure = (∑ c ∈ range (3 ^ J), f c) / 3 ^ J := by
  classical
  set s := range J
  let G : (Π i : s, Fin 3) → ℕ := fun y => ∑ i : s, (y i : ℕ) * 3 ^ (i : ℕ)
  have hG : ∀ d : ℕ → Fin 3, digitVal d J = G (s.restrict d) := by
    intro d
    simp only [digitVal, G, Finset.restrict]
    exact (Finset.sum_coe_sort s (fun i => (d i : ℕ) * 3 ^ i)).symm
  simp_rw [hG]
  have hl := lintegral_restrict_infinitePi (μ := fun _ : ℕ => (uniformPMF (Fin 3)).toMeasure)
    (s := s) (f := fun y => f (G y)) (measurable_of_countable _)
  rw [digitMeasure]
  refine hl.trans ?_
  rw [lintegral_fintype]
  have hsing : ∀ y : (Π i : s, Fin 3),
      Measure.pi (fun _ : s => (uniformPMF (Fin 3)).toMeasure) {y} = (3 ^ J)⁻¹ := by
    intro y
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp [uniformPMF_apply, s]
    exact ENNReal.inv_pow.symm
  simp_rw [hsing]
  rw [← Finset.sum_mul, div_eq_mul_inv]
  congr 1
  let e : (Π i : s, Fin 3) ≃ (Fin J → Fin 3) :=
    { toFun := fun y k => y ⟨k, by simp [s]⟩
      invFun := fun z i => z ⟨i, mem_range.1 i.2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have hGe : ∀ y, G y = (finFunctionFinEquiv (e y) : ℕ) := by
    intro y
    rw [finFunctionFinEquiv_apply]
    simp only [G, e, Equiv.coe_fn_mk]
    exact Finset.sum_bij' (fun i _ => (⟨i, mem_range.1 i.2⟩ : Fin J)) (fun k _ => ⟨k, by simp [s]⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  simp_rw [hGe]
  rw [Fintype.sum_equiv (e.trans finFunctionFinEquiv) (fun y => f (finFunctionFinEquiv (e y)))
    (fun c => f c) (fun _ => rfl)]
  exact Fin.sum_univ_eq_sum_range f (3 ^ J)

theorem digitVal_lt (d : ℕ → Fin 3) (J : ℕ) : digitVal d J < 3 ^ J := by
  induction J with
  | zero => simp [digitVal]
  | succ J ih =>
    rw [digitVal, sum_range_succ, ← digitVal, pow_succ]
    have := (d J).isLt
    nlinarith

theorem digitVal_mod_three (d : ℕ → Fin 3) {J : ℕ} (hJ : 1 ≤ J) : digitVal d J % 3 = d 0 := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
  rw [digitVal, sum_range_succ']
  have : 3 ∣ ∑ i ∈ range K, (d (i + 1) : ℕ) * 3 ^ (i + 1) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  simp only [pow_zero, mul_one]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd this, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (d 0).isLt]

/-- The units digit is nonzero exactly when `digitVal d J` is a unit, for `J ≥ 1`. -/
theorem digitVal_mem_unitReps {d : ℕ → Fin 3} {J : ℕ} (hJ : 1 ≤ J) :
    digitVal d J ∈ unitReps J ↔ (d 0 : ℕ) ≠ 0 := by
  rw [unitReps, mem_filter, mem_range, Nat.dvd_iff_mod_eq_zero, digitVal_mod_three d hJ]
  simp [digitVal_lt]

theorem measurable_digitVal (J : ℕ) : Measurable fun d : ℕ → Fin 3 => digitVal d J := by
  unfold digitVal
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_of_countable (fun x : Fin 3 => (x : ℕ))).comp (measurable_pi_apply i)).mul_const _

theorem regionSites_bounds {R : Region} {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ regionSites R N Set.univ) : 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := by
  classical
  unfold regionSites at hp
  exact sites_bounds (Finset.mem_filter.1 hp).1

/-- **Chebyshev for one cutoff.**  For a region of size at least `κN²`, the probability that the
units digit is nonzero and the normalized Weyl sum at cutoff `N` is at least `δ` is at most
`((v₃ h)² + 2)/(δ² κ² N²)`. -/
theorem digitMeasure_bad_le {R : Region} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {h : ℤ} (hh : h ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (hRN : κ * (N : ℝ) ^ 2 ≤ (regionSites R N Set.univ).card) :
    digitMeasure {d | (d 0 : ℕ) ≠ 0 ∧
        δ * (regionSites R N Set.univ).card ≤ ‖twistSum (digitVal d N) h (regionSites R N Set.univ)‖}
      ≤ ENNReal.ofReal ((((padicValInt 3 h) ^ 2 + 2 : ℕ) : ℝ) / (δ ^ 2 * κ ^ 2 * (N : ℝ) ^ 2)) := by
  classical
  set S := regionSites R N Set.univ with hS
  set M : ℝ := (S.card : ℝ) with hM
  set B : ℝ := ((((padicValInt 3 h) ^ 2 + 2 : ℕ) : ℝ)) * (N : ℝ) ^ 2 with hB
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hRN
  let F : ℕ → ENNReal := fun c => if ¬ 3 ∣ c then ENNReal.ofReal (‖twistSum c h S‖ ^ 2) else 0
  have hSb : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := fun p hp => regionSites_bounds hp
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := card_le_sq_of_bounds hSb; rw [sq]; exact_mod_cast this
  -- the second moment
  have hmom : ∑ c ∈ unitReps N, ‖twistSum c h S‖ ^ 2 ≤ (3 ^ N : ℝ) * B := by
    refine (twist_second_moment hN hh hSb).trans ?_
    have hφ : ((unitReps N).card : ℝ) ≤ 3 ^ N := by
      have : (unitReps N).card ≤ 3 ^ N := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hin : ((((padicValInt 3 h) ^ 2 + 1) * N ^ 2 + S.card : ℕ) : ℝ) ≤ B := by
      rw [hB]; push_cast; nlinarith
    exact mul_le_mul hφ hin (by positivity) (by positivity)
  have hint : ∫⁻ d, F (digitVal d N) ∂digitMeasure ≤ ENNReal.ofReal B := by
    rw [lintegral_digitVal, ← Finset.sum_filter]
    rw [show (range (3 ^ N)).filter (fun c => ¬ 3 ∣ c) = unitReps N from rfl]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.div_le_of_le_mul
    calc ENNReal.ofReal (∑ c ∈ unitReps N, ‖twistSum c h S‖ ^ 2) ≤ ENNReal.ofReal (3 ^ N * B) :=
          ENNReal.ofReal_le_ofReal hmom
      _ = 3 ^ N * ENNReal.ofReal B := by
          rw [ENNReal.ofReal_mul (by positivity)]; simp
      _ = ENNReal.ofReal B * 3 ^ N := mul_comm _ _
  set ε : ℝ := δ ^ 2 * M ^ 2 with hε
  have hεpos : 0 < ε := by positivity
  have hsub : {d : ℕ → Fin 3 | (d 0 : ℕ) ≠ 0 ∧ δ * M ≤ ‖twistSum (digitVal d N) h S‖}
      ⊆ {d | ENNReal.ofReal ε ≤ F (digitVal d N)} := by
    intro d ⟨hd0, hdS⟩
    simp only [Set.mem_ofPred_eq, F]
    have hu := (digitVal_mem_unitReps (d := d) hN).2 hd0
    rw [unitReps, mem_filter] at hu
    rw [if_pos hu.2]
    apply ENNReal.ofReal_le_ofReal
    rw [hε, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdS 2
  calc digitMeasure _ ≤ digitMeasure {d | ENNReal.ofReal ε ≤ F (digitVal d N)} := measure_mono hsub
    _ ≤ (∫⁻ d, F (digitVal d N) ∂digitMeasure) / ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div ((measurable_of_countable F).comp (measurable_digitVal N)).aemeasurable
          (by simpa using hεpos) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (B / ε) := (ENNReal.ofReal_div_of_pos hεpos).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hB, hε, div_le_div_iff₀ hεpos (by positivity)]
        have hv : (0:ℝ) ≤ ((((padicValInt 3 h) ^ 2 + 2 : ℕ) : ℝ)) := by positivity
        have h1 : κ * N ^ 2 ≤ M := hRN
        have h2 : (κ * N ^ 2) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ ((((padicValInt 3 h) ^ 2 + 2 : ℕ) : ℝ)) * δ ^ 2)]

theorem tsum_ne_top_of_eventually_le {u : ℕ → ENNReal} {C : ℝ}
    (hu : ∀ᶠ N : ℕ in atTop, u N ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2)) (hle : ∀ N, u N ≤ 1) :
    ∑' N, u N ≠ ⊤ := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hu
  set a : ℕ → ℝ := fun N => (if N < N0 then 1 else 0) + |C| * (1 / (N : ℝ) ^ 2)
  have ha0 : ∀ N, 0 ≤ a N := fun N => by
    simp only [a]; split_ifs <;> positivity
  have hsa : Summable a := by
    refine Summable.add ?_ ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _)
    apply summable_of_ne_finset_zero (s := range N0)
    intro N hN; simp only [mem_range] at hN; simp [hN]
  have hle' : ∀ N, u N ≤ ENNReal.ofReal (a N) := by
    intro N
    by_cases hN : N < N0
    · refine (hle N).trans ?_
      rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
      simp only [a, if_pos hN]; have : 0 ≤ |C| * (1 / (N : ℝ) ^ 2) := by positivity
      linarith
    · refine (hN0 N (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [a, if_neg hN, zero_add]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle')
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsa]
  exact ENNReal.ofReal_ne_top

/-- **Theorem M (b), Weyl form.**  For a fixed region family of quadratic size, almost every
digit sequence with nonzero units digit has vanishing normalized Weyl sums at every frequency.
Ingredients: (a), Chebyshev (`digitMeasure_bad_le`), Borel–Cantelli
(`measure_limsup_atTop_eq_zero`, summable `1/N²`), and a countable intersection over
`h` and `δ = 1/m`. -/
@[blueprint (title := "Theorem M (b): almost every 3-adic twist has vanishing Weyl sums")]
theorem ae_twist_weyl (R : Region) {κ : ℝ} (hκ : 0 < κ)
    (hR : ∀ᶠ N : ℕ in atTop, κ * (N : ℝ) ^ 2 ≤ (regionSites R N Set.univ).card) :
    ∀ᵐ d ∂digitMeasure, (d 0 : ℕ) ≠ 0 → ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => ‖twistSum (digitVal d N) h (regionSites R N Set.univ)‖ /
        (regionSites R N Set.univ).card) atTop (nhds 0) := by
  set B : ℤ → ℕ → ℕ → Set (ℕ → Fin 3) := fun h m N => {d | (d 0 : ℕ) ≠ 0 ∧
    (1 / ((m : ℝ) + 1)) * (regionSites R N Set.univ).card ≤
      ‖twistSum (digitVal d N) h (regionSites R N Set.univ)‖}
  have key : ∀ h : ℤ, h ≠ 0 → ∀ m : ℕ, ∀ᵐ d ∂digitMeasure, ∀ᶠ N in atTop, d ∉ B h m N := by
    intro h hh m
    apply ae_eventually_notMem
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    apply tsum_ne_top_of_eventually_le (C := (((padicValInt 3 h) ^ 2 + 2 : ℕ) : ℝ) /
      ((1 / ((m : ℝ) + 1)) ^ 2 * κ ^ 2))
    · filter_upwards [hR, eventually_ge_atTop 1] with N hN hN1
      refine (digitMeasure_bad_le hκ hδ hh hN1 hN).trans (le_of_eq ?_)
      congr 1; field_simp
    · intro N; exact prob_le_one
  have hall : ∀ᵐ d ∂digitMeasure, ∀ h : ℤ, ∀ m : ℕ, h ≠ 0 → ∀ᶠ N in atTop, d ∉ B h m N := by
    rw [ae_all_iff]; intro h; rw [ae_all_iff]; intro m
    by_cases hh : h = 0
    · exact ae_of_all _ fun _ h0 => absurd hh h0
    · filter_upwards [key h hh m] with d hd _ using hd
  filter_upwards [hall] with d hd hd0 h hh
  have hpos : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < (regionSites R N Set.univ).card := by
    filter_upwards [hR, eventually_ge_atTop 1] with N hN hN1
    have : (0:ℝ) < N := by exact_mod_cast hN1
    exact lt_of_lt_of_le (by positivity) hN
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hd h m hh, hpos] with N hN hNp
  simp only [B, Set.mem_setOf_eq, not_and, not_le] at hN
  have := hN hd0
  rw [div_lt_iff₀ hNp]
  calc _ < 1 / ((m : ℝ) + 1) * (regionSites R N Set.univ).card := this
    _ ≤ ε * _ := by gcongr

theorem twistPoint_nonneg_lt_one (c n j : ℕ) : 0 ≤ twistPoint c n j ∧ twistPoint c n j < 1 := by
  unfold twistPoint
  have h3 : (0 : ℚ) < 3 ^ j := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one h3]
  have := Nat.mod_lt (c * 2 ^ n) (show 0 < 3 ^ j by positivity)
  exact_mod_cast this

/-- (b) for countably many fixed region families at once. -/
theorem ae_twist_weyl_countable (R : ℕ → Region) {κ : ℕ → ℝ} (hκ : ∀ k, 0 < κ k)
    (hR : ∀ k, ∀ᶠ N : ℕ in atTop, κ k * (N : ℝ) ^ 2 ≤ (regionSites (R k) N Set.univ).card) :
    ∀ᵐ d ∂digitMeasure, (d 0 : ℕ) ≠ 0 → ∀ k, ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => ‖twistSum (digitVal d N) h (regionSites (R k) N Set.univ)‖ /
        (regionSites (R k) N Set.univ).card) atTop (nhds 0) := by
  have := ae_all_iff.2 fun k => ae_twist_weyl (R k) (hκ k) (hR k)
  filter_upwards [this] with d hd hd0 k h hh using hd k hd0 h hh

/-- **Weyl's criterion for triangular arrays** (literature; Weyl 1916, cf. Kuipers–Niederreiter,
*Uniform Distribution of Sequences*, Ch. 1, Thm 2.1, whose proof applies verbatim to arrays).
For finite nonempty point families `S N` with values in `[0, 1)`: if every nonzero frequency's
normalized exponential sum tends to 0, then every interval `[l, u)` gets asymptotic share
`u − l`.  Mathlib has no Weyl criterion at the pin, so it is a named hypothesis. -/
def WeylCriterionArrays : Prop :=
  ∀ (S : ℕ → Finset (ℕ × ℕ)) (x : ℕ → ℕ × ℕ → ℚ),
    (∀ N, ∀ p ∈ S N, 0 ≤ x N p ∧ x N p < 1) →
    (∀ᶠ N in atTop, (S N).Nonempty) →
    (∀ h : ℤ, h ≠ 0 → Tendsto (fun N => ‖∑ p ∈ S N, eh h (x N p)‖ / (S N).card) atTop (nhds 0)) →
    ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 →
      Tendsto (fun N => (((S N).filter fun p => x N p ∈ Set.Ico l u).card : ℚ) / (S N).card)
        atTop (nhds (u - l))

/-- **Theorem M (b), interval form**, given Weyl's criterion: for almost every twist the twisted
points of a fixed region of quadratic size are equidistributed. -/
@[blueprint (title := "Theorem M: almost every 3-adic twist of the triangle is equidistributed")]
theorem ae_twist_equidistributed (hW : WeylCriterionArrays) (R : Region) {κ : ℝ} (hκ : 0 < κ)
    (hR : ∀ᶠ N : ℕ in atTop, κ * (N : ℝ) ^ 2 ≤ (regionSites R N Set.univ).card) :
    ∀ᵐ d ∂digitMeasure, (d 0 : ℕ) ≠ 0 → ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 →
      Tendsto (fun N : ℕ =>
        (((regionSites R N Set.univ).filter fun p =>
            twistPoint (digitVal d N) p.1 p.2 ∈ Set.Ico l u).card : ℚ) /
          (regionSites R N Set.univ).card) atTop (nhds (u - l)) := by
  filter_upwards [ae_twist_weyl R hκ hR] with d hd hd0 l u hl hlu hu
  refine hW (fun N => regionSites R N Set.univ) (fun N p => twistPoint (digitVal d N) p.1 p.2)
    (fun N p _ => twistPoint_nonneg_lt_one _ _ _) ?_ (fun h hh => hd hd0 h hh) l u hl hlu hu
  filter_upwards [hR, eventually_ge_atTop 1] with N hN hN1
  have : (0:ℝ) < N := by exact_mod_cast hN1
  have : (0:ℝ) < (regionSites R N Set.univ).card := lt_of_lt_of_le (by positivity) hN
  exact Finset.card_pos.1 (by exact_mod_cast this)

/-! ## (c) LowDigitNormality -/

/-- Sites of the powers' triangle through row `N` in columns `j ≤ J N`, with points in `E`. -/
noncomputable def lowSites (J : ℕ → ℕ) (N : ℕ) (E : Set ℚ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N E).filter fun p => p.2 ≤ J N

/-- **LowDigitNormality(J)** (strips.md E5, open for `J = N^δ`): the lowest `J(N)` ternary digits
of `2^n`, `n ≤ N`, are normal on average.  The node is share-free, since its strip has share
`→ 0` when `J = o(N)`.  For `J ≍ N` it is equivalent to normality of `C₃` by the cofinal-strip
transfer (`normal_of_equidistributed`). -/
def LowDigitNormality (J : ℕ → ℕ) : Prop :=
  ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun N => ((lowSites J N (Set.Ico l u)).card : ℚ) / (lowSites J N Set.univ).card)
      atTop (nhds (u - l))

/-- **Theorem A as a hypothesis** (strips.md A3).  It is proved, as `abs_stripWord_card_sub_le`
together with `point_mem_cell_iff_stripWord`, in `ConjecturePoolStrips.lean`,
and is not re-proved here.  In words: over `T` consecutive
exponents, the number of `n` whose point at column `j` lies in the depth-`r` cell `w` is
`T/3^r` up to `3^⌈j/2⌉ (1 + j log 3)²`, for `1 ≤ r < j`. -/
def ColumnCellBound : Prop :=
  ∀ j r : ℕ, 2 ≤ j → 1 ≤ r → r < j → ∀ w : ℕ, w < 3 ^ r → ∀ s T : ℕ,
    |((((range T).image (· + s)).filter fun n =>
        point 2 3 n j ∈ Set.Ico ((w : ℚ) / 3 ^ r) (((w : ℚ) + 1) / 3 ^ r)).card : ℝ)
      - (T : ℝ) / 3 ^ r|
      ≤ 3 ^ ((j + 1) / 2) * (1 + j * Real.log 3) ^ 2

theorem exists_three_pow_le_two_pow (j : ℕ) : ∃ n, 3 ^ j ≤ 2 ^ n :=
  ⟨2 * j, by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j⟩

/-- The first exponent of column `j`: the least `n` with `3^j ≤ 2^n`. -/
noncomputable def colStart (j : ℕ) : ℕ := Nat.find (exists_three_pow_le_two_pow j)

theorem three_pow_le_two_pow_iff {j n : ℕ} : 3 ^ j ≤ 2 ^ n ↔ colStart j ≤ n := by
  constructor
  · intro h; exact Nat.find_min' _ h
  · intro h
    exact (Nat.find_spec (exists_three_pow_le_two_pow j)).trans (Nat.pow_le_pow_right (by norm_num) h)

theorem one_le_colStart {j : ℕ} (hj : 1 ≤ j) : 1 ≤ colStart j := by
  by_contra h
  have h0 : colStart j = 0 := by omega
  have := three_pow_le_two_pow_iff.2 h0.le
  have : 3 ≤ 3 ^ j := Nat.le_self_pow (by omega) 3
  simp at *; omega

theorem colStart_le (j : ℕ) : colStart j ≤ 2 * j :=
  three_pow_le_two_pow_iff.1 (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j)

/-- The exponents of column `j` up to row `N`, with point in `E`. -/
noncomputable def colSet (N j : ℕ) (E : Set ℚ) : Finset ℕ := by
  classical
  exact (Icc (colStart j) N).filter fun n => point 2 3 n j ∈ E

theorem card_lowSites_eq (J : ℕ → ℕ) (N : ℕ) (E : Set ℚ) :
    (lowSites J N E).card = ∑ j ∈ Icc 1 (J N), (colSet N j E).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Icc 1 (J N))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_Icc] at hj
    rw [show (colSet N j E).card = ((colSet N j E).map
      ⟨fun n => (n, j), fun a b h => by simpa using h⟩).card from (card_map _).symm]
    apply congrArg
    ext ⟨n, j'⟩
    unfold lowSites colSet
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hs, hjJ⟩, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_sites (by norm_num)).1 hs
      exact ⟨n, ⟨⟨three_pow_le_two_pow_iff.1 h4, h2⟩, h5⟩, rfl⟩
    · rintro ⟨m, ⟨⟨hm1, hm2⟩, hm3⟩, he⟩
      change (m, j) = (n, j') at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨⟨(mem_sites (by norm_num)).2 ⟨(one_le_colStart hj.1).trans hm1, hm2, hj.1,
        three_pow_le_two_pow_iff.2 hm1, hm3⟩, hj.2⟩, rfl⟩
  · intro p hp
    unfold lowSites at hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe]
    have := sites_bounds hp.1
    exact mem_Icc.2 ⟨this.2.2.1, hp.2⟩

theorem card_filter_Ico_eq_sum (X : Finset ℕ) (f : ℕ → ℚ) {q : ℚ} (hq : 0 < q) {a b : ℕ}
    (hab : a ≤ b) :
    (X.filter fun n => f n ∈ Set.Ico ((a : ℚ) / q) ((b : ℚ) / q)).card =
      ∑ w ∈ Ico a b, (X.filter fun n => f n ∈ Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q)).card := by
  classical
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ← ih]
    rw [← card_union_of_disjoint]
    · congr 1
      ext n
      simp only [mem_filter, mem_union, Set.mem_Ico]
      push_cast
      have h1 : (a : ℚ) / q ≤ b / q := div_le_div_of_nonneg_right (by exact_mod_cast hab) hq.le
      have h2 : (b : ℚ) / q ≤ (b + 1) / q := div_le_div_of_nonneg_right (by linarith) hq.le
      constructor
      · rintro ⟨hn, h3, h4⟩
        by_cases h5 : f n < b / q
        · exact Or.inl ⟨hn, h3, h5⟩
        · exact Or.inr ⟨hn, le_of_not_gt h5, h4⟩
      · rintro (⟨hn, h3, h4⟩ | ⟨hn, h3, h4⟩)
        · exact ⟨hn, h3, lt_of_lt_of_le h4 h2⟩
        · exact ⟨hn, le_trans h1 h3, h4⟩
    · rw [disjoint_filter]
      intro n _ h1 h2
      exact absurd h2.1 (not_le.2 h1.2)

theorem Icc_eq_image_range (s N : ℕ) : Icc s N = (range (N + 1 - s)).image (· + s) := by
  ext n
  simp only [mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨n - s, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

/-- The error term of Theorem A at column `j`. -/
noncomputable def cellErr (j : ℕ) : ℝ := 3 ^ ((j + 1) / 2) * (1 + j * Real.log 3) ^ 2

theorem cellErr_nonneg (j : ℕ) : 0 ≤ cellErr j := by
  unfold cellErr
  have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  positivity

theorem colSet_mono {N j : ℕ} {E E' : Set ℚ} (h : E ⊆ E') :
    (colSet N j E).card ≤ (colSet N j E').card := by
  classical
  unfold colSet
  exact card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, h hn.2⟩

theorem card_colSet_univ (N j : ℕ) : (colSet N j Set.univ).card = N + 1 - colStart j := by
  classical
  unfold colSet
  simp

theorem col_cell_bound (hA : ColumnCellBound) {j r : ℕ} (h2j : 2 ≤ j) (hr : 1 ≤ r) (hrj : r < j)
    {w : ℕ} (hw : w < 3 ^ r) (N : ℕ) :
    |((colSet N j (Set.Ico ((w : ℚ) / 3 ^ r) (((w : ℚ) + 1) / 3 ^ r))).card : ℝ)
      - ((N + 1 - colStart j : ℕ) : ℝ) / 3 ^ r| ≤ cellErr j := by
  classical
  have := hA j r h2j hr hrj w hw (colStart j) (N + 1 - colStart j)
  unfold colSet cellErr
  rw [Icc_eq_image_range]
  convert this

theorem col_lower (hA : ColumnCellBound) {j r : ℕ} (h2j : 2 ≤ j) (hr : 1 ≤ r) (hrj : r < j)
    (N : ℕ) {l u : ℚ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
    (((u : ℝ) - l) - 2 / 3 ^ r) * ((N + 1 - colStart j : ℕ) : ℝ) - 3 ^ r * cellErr j
      ≤ ((colSet N j (Set.Ico l u)).card : ℝ) := by
  classical
  set q : ℚ := 3 ^ r with hq
  set T : ℝ := ((N + 1 - colStart j : ℕ) : ℝ)
  have hqpos : (0 : ℚ) < q := by positivity
  have hQpos : (0 : ℝ) < 3 ^ r := by positivity
  have hT : 0 ≤ T := by positivity
  have hE := cellErr_nonneg j
  set a := ⌈l * q⌉₊
  set b := ⌊u * q⌋₊
  have ha : (a : ℚ) < l * q + 1 := Nat.ceil_lt_add_one (mul_nonneg hl hqpos.le)
  have ha' : l * q ≤ a := Nat.le_ceil _
  have hb : u * q < b + 1 := Nat.lt_floor_add_one _
  have hb' : (b : ℚ) ≤ u * q := Nat.floor_le (mul_nonneg (hl.trans hlu.le) hqpos.le)
  have hbq : b ≤ 3 ^ r := by
    have : (b : ℚ) ≤ (3 ^ r : ℕ) := by push_cast; nlinarith
    exact_mod_cast this
  have hba : ((u : ℝ) - l) * 3 ^ r - 2 ≤ (b : ℝ) - a := by
    have : (u - l) * q - 2 ≤ (b : ℚ) - a := by linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; rw [hq] at this; push_cast at this; linarith
  by_cases hab : a ≤ b
  · have hsub : Set.Ico ((a : ℚ) / q) ((b : ℚ) / q) ⊆ Set.Ico l u := by
      intro x ⟨h1, h2⟩
      refine ⟨le_trans ?_ h1, lt_of_lt_of_le h2 ?_⟩
      · rw [le_div_iff₀ hqpos]; exact ha'
      · rw [div_le_iff₀ hqpos]; exact hb'
    have hmono := colSet_mono (N := N) (j := j) hsub
    have hsum : (colSet N j (Set.Ico ((a : ℚ) / q) ((b : ℚ) / q))).card =
        ∑ w ∈ Ico a b, (colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card := by
      unfold colSet
      convert card_filter_Ico_eq_sum (Icc (colStart j) N) (fun n => point 2 3 n j) hqpos hab
    have hcell : ∀ w ∈ Ico a b, T / 3 ^ r - cellErr j ≤
        ((colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card : ℝ) := by
      intro w hw
      have hw' : w < 3 ^ r := lt_of_lt_of_le (mem_Ico.1 hw).2 hbq
      have := col_cell_bound hA h2j hr hrj hw' N
      rw [abs_le] at this
      linarith [this.1]
    have hlow : ((b : ℝ) - a) * (T / 3 ^ r - cellErr j) ≤
        ((colSet N j (Set.Ico l u)).card : ℝ) := by
      calc ((b : ℝ) - a) * (T / 3 ^ r - cellErr j)
          = ∑ w ∈ Ico a b, (T / 3 ^ r - cellErr j) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast [hab]; ring
        _ ≤ ∑ w ∈ Ico a b, ((colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card : ℝ) :=
            sum_le_sum hcell
        _ = ((colSet N j (Set.Ico ((a : ℚ) / q) ((b : ℚ) / q))).card : ℝ) := by
            rw [hsum]; push_cast; rfl
        _ ≤ _ := by exact_mod_cast hmono
    have hba3 : (b : ℝ) - a ≤ 3 ^ r := by
      have : (b : ℝ) ≤ 3 ^ r := by exact_mod_cast hbq
      have : (0 : ℝ) ≤ a := by positivity
      linarith
    have hba0 : (0 : ℝ) ≤ b - a := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    have e1 : (((u : ℝ) - l) - 2 / 3 ^ r) * T = (((u : ℝ) - l) * 3 ^ r - 2) * (T / 3 ^ r) := by
      field_simp
    rw [e1]
    have hTQ : 0 ≤ T / 3 ^ r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hba hTQ, mul_le_mul_of_nonneg_right hba3 hE]
  · have hneg : ((u : ℝ) - l) * 3 ^ r - 2 < 0 := by
      have : (b : ℝ) < a := by exact_mod_cast not_le.1 hab
      linarith
    have e1 : (((u : ℝ) - l) - 2 / 3 ^ r) * T = (((u : ℝ) - l) * 3 ^ r - 2) * (T / 3 ^ r) := by
      field_simp
    rw [e1]
    have hTQ : 0 ≤ T / 3 ^ r := by positivity
    have : (((u : ℝ) - l) * 3 ^ r - 2) * (T / 3 ^ r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le hTQ
    have : (0 : ℝ) ≤ 3 ^ r * cellErr j := by positivity
    have : (0 : ℝ) ≤ ((colSet N j (Set.Ico l u)).card : ℝ) := by positivity
    linarith

theorem col_upper (hA : ColumnCellBound) {j r : ℕ} (h2j : 2 ≤ j) (hr : 1 ≤ r) (hrj : r < j)
    (N : ℕ) {l u : ℚ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
    ((colSet N j (Set.Ico l u)).card : ℝ) ≤
      (((u : ℝ) - l) + 2 / 3 ^ r) * ((N + 1 - colStart j : ℕ) : ℝ) + 3 ^ r * cellErr j := by
  classical
  set q : ℚ := 3 ^ r with hq
  set T : ℝ := ((N + 1 - colStart j : ℕ) : ℝ)
  have hqpos : (0 : ℚ) < q := by positivity
  have hQpos : (0 : ℝ) < 3 ^ r := by positivity
  have hT : 0 ≤ T := by positivity
  have hE := cellErr_nonneg j
  set a := ⌊l * q⌋₊
  set b := ⌈u * q⌉₊
  have ha : l * q < a + 1 := Nat.lt_floor_add_one _
  have ha' : (a : ℚ) ≤ l * q := Nat.floor_le (mul_nonneg hl hqpos.le)
  have hb : (b : ℚ) < u * q + 1 := Nat.ceil_lt_add_one (mul_nonneg (hl.trans hlu.le) hqpos.le)
  have hb' : u * q ≤ b := Nat.le_ceil _
  have hbq : b ≤ 3 ^ r := by
    apply Nat.ceil_le.2
    push_cast; rw [hq]; nlinarith
  have hab : a ≤ b := by
    have : (a : ℚ) ≤ b := by nlinarith
    exact_mod_cast this
  have hba : (b : ℝ) - a ≤ ((u : ℝ) - l) * 3 ^ r + 2 := by
    have : (b : ℚ) - a ≤ (u - l) * q + 2 := by linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; rw [hq] at this; push_cast at this; linarith
  have hsub : Set.Ico l u ⊆ Set.Ico ((a : ℚ) / q) ((b : ℚ) / q) := by
    intro x ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, lt_of_lt_of_le h2 ?_⟩
    · rw [div_le_iff₀ hqpos]; exact ha'
    · rw [le_div_iff₀ hqpos]; exact hb'
  have hmono := colSet_mono (N := N) (j := j) hsub
  have hsum : (colSet N j (Set.Ico ((a : ℚ) / q) ((b : ℚ) / q))).card =
      ∑ w ∈ Ico a b, (colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card := by
    unfold colSet
    convert card_filter_Ico_eq_sum (Icc (colStart j) N) (fun n => point 2 3 n j) hqpos hab
  have hcell : ∀ w ∈ Ico a b,
      ((colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card : ℝ) ≤ T / 3 ^ r + cellErr j := by
    intro w hw
    have hw' : w < 3 ^ r := lt_of_lt_of_le (mem_Ico.1 hw).2 hbq
    have := col_cell_bound hA h2j hr hrj hw' N
    rw [abs_le] at this
    linarith [this.2]
  have hup : ((colSet N j (Set.Ico l u)).card : ℝ) ≤ ((b : ℝ) - a) * (T / 3 ^ r + cellErr j) := by
    calc ((colSet N j (Set.Ico l u)).card : ℝ)
        ≤ ((colSet N j (Set.Ico ((a : ℚ) / q) ((b : ℚ) / q))).card : ℝ) := by exact_mod_cast hmono
      _ = ∑ w ∈ Ico a b, ((colSet N j (Set.Ico ((w : ℚ) / q) (((w : ℚ) + 1) / q))).card : ℝ) := by
          rw [hsum]; push_cast; rfl
      _ ≤ ∑ w ∈ Ico a b, (T / 3 ^ r + cellErr j) := sum_le_sum hcell
      _ = ((b : ℝ) - a) * (T / 3 ^ r + cellErr j) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast [hab]; ring
  have hba3 : (b : ℝ) - a ≤ 3 ^ r := by
    have : (b : ℝ) ≤ 3 ^ r := by exact_mod_cast hbq
    have : (0 : ℝ) ≤ a := by positivity
    linarith
  have e1 : (((u : ℝ) - l) + 2 / 3 ^ r) * T = (((u : ℝ) - l) * 3 ^ r + 2) * (T / 3 ^ r) := by
    field_simp
  rw [e1]
  have hTQ : 0 ≤ T / 3 ^ r := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hba hTQ, mul_le_mul_of_nonneg_right hba3 hE]

theorem sum_small_cols_le (K r N : ℕ) (T : ℕ → ℝ) (hT0 : ∀ j, 0 ≤ T j) (hT : ∀ j, T j ≤ N + 1) :
    ∑ j ∈ Icc 1 K, (if j ≤ r then T j else 0) ≤ r * ((N : ℝ) + 1) := by
  classical
  rw [← sum_filter]
  calc ∑ j ∈ (Icc 1 K).filter (· ≤ r), T j ≤ ∑ j ∈ (Icc 1 K).filter (· ≤ r), ((N : ℝ) + 1) :=
        sum_le_sum fun j _ => hT j
    _ = ((Icc 1 K).filter (· ≤ r)).card * ((N : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ r * ((N : ℝ) + 1) := by
        gcongr
        have : ((Icc 1 K).filter (· ≤ r)).card ≤ (Icc 1 r).card :=
          card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
        simp at this; exact_mod_cast this

theorem lowSites_sandwich (hA : ColumnCellBound) (J : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (N : ℕ)
    {l u : ℚ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
    (((u : ℝ) - l) - 2 / 3 ^ r) * (lowSites J N Set.univ).card
        - 3 ^ r * ∑ j ∈ Icc 1 (J N), cellErr j - r * ((N : ℝ) + 1)
      ≤ ((lowSites J N (Set.Ico l u)).card : ℝ) ∧
    ((lowSites J N (Set.Ico l u)).card : ℝ) ≤
      (((u : ℝ) - l) + 2 / 3 ^ r) * (lowSites J N Set.univ).card
        + 3 ^ r * ∑ j ∈ Icc 1 (J N), cellErr j + r * ((N : ℝ) + 1) := by
  set T : ℕ → ℝ := fun j => ((N + 1 - colStart j : ℕ) : ℝ)
  have hT0 : ∀ j, 0 ≤ T j := fun j => by positivity
  have hT1 : ∀ j, T j ≤ N + 1 := fun j => by
    simp only [T]; have : N + 1 - colStart j ≤ N + 1 := Nat.sub_le _ _
    exact_mod_cast this
  have hD : ((lowSites J N Set.univ).card : ℝ) = ∑ j ∈ Icc 1 (J N), T j := by
    rw [card_lowSites_eq]; push_cast; simp only [card_colSet_univ, T]
  have hC : ((lowSites J N (Set.Ico l u)).card : ℝ) =
      ∑ j ∈ Icc 1 (J N), ((colSet N j (Set.Ico l u)).card : ℝ) := by
    rw [card_lowSites_eq]; push_cast; rfl
  have hcolT : ∀ j, ((colSet N j (Set.Ico l u)).card : ℝ) ≤ T j := fun j => by
    have := colSet_mono (N := N) (j := j) (Set.subset_univ (Set.Ico l u))
    rw [card_colSet_univ] at this; simp only [T]; exact_mod_cast this
  have hul : 0 < (u : ℝ) - l := by have : (l : ℝ) < u := by exact_mod_cast hlu
                                   linarith
  have hul1 : (u : ℝ) - l ≤ 1 := by
    have : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    have : (0 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have h3r : (0 : ℝ) < 2 / 3 ^ r := by positivity
  have hsmall := sum_small_cols_le (J N) r N T hT0 hT1
  have hEs : 0 ≤ ∑ j ∈ Icc 1 (J N), cellErr j := sum_nonneg fun j _ => cellErr_nonneg j
  constructor
  · rw [hD, hC]
    have hcol : ∀ j ∈ Icc 1 (J N), (((u : ℝ) - l) - 2 / 3 ^ r) * T j - 3 ^ r * cellErr j
        - (if j ≤ r then T j else 0) ≤ ((colSet N j (Set.Ico l u)).card : ℝ) := by
      intro j hj
      have hE := cellErr_nonneg j
      by_cases hjr : j ≤ r
      · rw [if_pos hjr]
        have : (0:ℝ) ≤ ((colSet N j (Set.Ico l u)).card : ℝ) := by positivity
        have hTj := hT0 j
        have h1 : (((u : ℝ) - l) - 2 / 3 ^ r) * T j ≤ 1 * T j :=
          mul_le_mul_of_nonneg_right (by linarith) hTj
        have h2 : (0:ℝ) ≤ 3 ^ r * cellErr j := by positivity
        linarith
      · rw [if_neg hjr, sub_zero]
        exact col_lower hA (by omega) hr (by omega) N hl hlu hu
    have := sum_le_sum hcol
    simp only [sum_sub_distrib, ← mul_sum] at this
    linarith
  · rw [hD, hC]
    have hcol : ∀ j ∈ Icc 1 (J N), ((colSet N j (Set.Ico l u)).card : ℝ) ≤
        (((u : ℝ) - l) + 2 / 3 ^ r) * T j + 3 ^ r * cellErr j + (if j ≤ r then T j else 0) := by
      intro j hj
      have hE := cellErr_nonneg j
      by_cases hjr : j ≤ r
      · rw [if_pos hjr]
        have := hcolT j
        have h1 : 0 ≤ (((u : ℝ) - l) + 2 / 3 ^ r) * T j := mul_nonneg (by linarith) (hT0 j)
        have h2 : (0:ℝ) ≤ 3 ^ r * cellErr j := by positivity
        linarith
      · rw [if_neg hjr, add_zero]
        exact col_upper hA (by omega) hr (by omega) N hl hlu hu
    have := sum_le_sum hcol
    simp only [sum_add_distrib, ← mul_sum] at this
    linarith

theorem cellErr_le {j K : ℕ} (hjK : j ≤ K) :
    cellErr j ≤ 3 * (3 : ℝ) ^ ((K : ℝ) / 2) * (2 * ((K : ℝ) + 1)) ^ 2 := by
  unfold cellErr
  have hlog : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hjK' : (j : ℝ) ≤ K := by exact_mod_cast hjK
  have h1 : (3 : ℝ) ^ ((j + 1) / 2) ≤ 3 * (3 : ℝ) ^ ((K : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have : (((j + 1) / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 + 1 := by
      have : 2 * ((j + 1) / 2) ≤ K + 1 := by omega
      have : (2 * (((j + 1) / 2 : ℕ) : ℝ)) ≤ K + 1 := by exact_mod_cast this
      linarith
    calc (3 : ℝ) ^ ((((j + 1) / 2 : ℕ)) : ℝ) ≤ 3 ^ ((K : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = 3 * 3 ^ ((K : ℝ) / 2) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h2 : (1 + (j : ℝ) * Real.log 3) ^ 2 ≤ (2 * ((K : ℝ) + 1)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem colStart_bound_sum {K N : ℕ} (hKN : 4 * K ≤ N) :
    (K : ℝ) * N / 2 ≤ ∑ j ∈ Icc 1 K, ((N + 1 - colStart j : ℕ) : ℝ) := by
  calc (K : ℝ) * N / 2 = ∑ j ∈ Icc 1 K, ((N : ℝ) / 2) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        rw [mem_Icc] at hj
        have := colStart_le j
        have h : N ≤ 2 * (N + 1 - colStart j) := by omega
        have : (N : ℝ) ≤ 2 * ((N + 1 - colStart j : ℕ) : ℝ) := by exact_mod_cast h
        linarith

theorem eventually_four_mul_le {J : ℕ → ℕ}
    (hsmall : Tendsto (fun N : ℕ => (3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2 / N)
      atTop (nhds 0)) : ∀ᶠ N : ℕ in atTop, 4 * J N ≤ N := by
  filter_upwards [hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num)),
    eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [div_lt_iff₀ hNpos] at hN
  have h1 : (1 : ℝ) ≤ 3 ^ ((J N : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (J N : ℝ) ≤ ((J N : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : ((J N : ℝ) + 1) ^ 2 ≤ 3 ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((J N : ℝ) + 1)]
  have : (4 * J N : ℝ) ≤ N := by linarith
  exact_mod_cast this

/-- **The proved rung** (strips.md A4): given Theorem A, `LowDigitNormality J` holds whenever
`J → ∞` and `3^(J/2) (J+1)² = o(N)`, for instance `J = ⌊(2−ε) log₃ N⌋`. -/
@[blueprint (title := "LowDigitNormality holds at height below 2 log_3 N, given Theorem A")]
theorem lowDigitNormality_of_columnCellBound (hA : ColumnCellBound) {J : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop)
    (hsmall : Tendsto (fun N : ℕ => (3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2 / N)
      atTop (nhds 0)) :
    LowDigitNormality J := by
  intro l u hl hlu hu
  set D : ℕ → ℝ := fun N => ((lowSites J N Set.univ).card : ℝ) with hDdef
  set C : ℕ → ℝ := fun N => ((lowSites J N (Set.Ico l u)).card : ℝ) with hCdef
  set SE : ℕ → ℝ := fun N => ∑ j ∈ Icc 1 (J N), cellErr j with hSEdef
  set X : ℕ → ℝ := fun N => (3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2 / N with hXdef
  have hgood : ∀ᶠ N : ℕ in atTop, 4 * J N ≤ N ∧ 1 ≤ J N ∧ 1 ≤ N :=
    (eventually_four_mul_le hsmall).and ((hJ.eventually (eventually_ge_atTop 1)).and
      (eventually_ge_atTop 1))
  have hDlow : ∀ N, 4 * J N ≤ N → (J N : ℝ) * N / 2 ≤ D N := by
    intro N hN
    simp only [hDdef]
    rw [card_lowSites_eq]; push_cast; simp only [card_colSet_univ]
    exact colStart_bound_sum hN
  have hSE : ∀ N, SE N ≤ J N * (3 * (3 : ℝ) ^ ((J N : ℝ) / 2) * (2 * ((J N : ℝ) + 1)) ^ 2) := by
    intro N
    calc SE N ≤ ∑ j ∈ Icc 1 (J N), (3 * (3 : ℝ) ^ ((J N : ℝ) / 2) * (2 * ((J N : ℝ) + 1)) ^ 2) :=
          sum_le_sum fun j hj => cellErr_le (mem_Icc.1 hj).2
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hSE0 : ∀ N, 0 ≤ SE N := fun N => sum_nonneg fun j _ => cellErr_nonneg j
  have herr : ∀ r : ℕ, Tendsto (fun N => (3 ^ r * SE N + r * ((N : ℝ) + 1)) / D N) atTop (nhds 0) := by
    intro r
    have hK : Tendsto (fun N => (J N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hJ
    have hlim : Tendsto (fun N => 24 * 3 ^ r * X N + 4 * r / (J N : ℝ)) atTop (nhds 0) := by
      have := (hsmall.const_mul (24 * 3 ^ r)).add (hK.const_div_atTop (4 * (r : ℝ)))
      simpa using this
    apply squeeze_zero' _ _ hlim
    · filter_upwards [hgood] with N hN
      have := hDlow N hN.1
      apply div_nonneg (add_nonneg (mul_nonneg (by positivity) (hSE0 N)) (by positivity))
      exact le_trans (by positivity) this
    · filter_upwards [hgood] with N ⟨h4, hK1, hN1⟩
      have hDl := hDlow N h4
      have hKpos : (0 : ℝ) < J N := by exact_mod_cast hK1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hDpos : 0 < D N := lt_of_lt_of_le (by positivity) hDl
      rw [div_le_iff₀ hDpos]
      have hcoef : 0 ≤ 24 * 3 ^ r * X N + 4 * r / (J N : ℝ) := by
        simp only [hXdef]; positivity
      have hRHS : 24 * 3 ^ r * X N * ((J N : ℝ) * N / 2) + 4 * r / (J N : ℝ) * ((J N : ℝ) * N / 2)
          = 12 * 3 ^ r * (J N : ℝ) * ((3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2) + 2 * r * N := by
        simp only [hXdef]; field_simp; ring
      have hle := mul_le_mul_of_nonneg_left hDl hcoef
      have hS := hSE N
      have h3r : (0 : ℝ) < 3 ^ r := by positivity
      have hSr := mul_le_mul_of_nonneg_left hS h3r.le
      have hr1 : (r : ℝ) * ((N : ℝ) + 1) ≤ 2 * r * N := by
        have h0 : (0 : ℝ) ≤ r := by positivity
        have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        nlinarith [mul_le_mul_of_nonneg_left h1 h0]
      have hid : (3 : ℝ) ^ r * ((J N : ℝ) * (3 * (3 : ℝ) ^ ((J N : ℝ) / 2) * (2 * ((J N : ℝ) + 1)) ^ 2))
          = 12 * 3 ^ r * (J N : ℝ) * ((3 : ℝ) ^ ((J N : ℝ) / 2) * ((J N : ℝ) + 1) ^ 2) := by ring
      have e2 : (24 * 3 ^ r * X N + 4 * r / (J N : ℝ)) * ((J N : ℝ) * N / 2) =
          24 * 3 ^ r * X N * ((J N : ℝ) * N / 2) + 4 * r / (J N : ℝ) * ((J N : ℝ) * N / 2) := by ring
      linarith
  have hpick : ∀ g : ℝ, 0 < g → ∃ r : ℕ, 1 ≤ r ∧ 2 / (3 : ℝ) ^ r < g / 2 := by
    intro g hg
    obtain ⟨r, hr⟩ := exists_nat_gt (4 / g)
    have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
    refine ⟨r, by exact_mod_cast hr0, ?_⟩
    have h3 : (r : ℝ) < 3 ^ r := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hg).1 hr
    nlinarith
  have hDpos : ∀ᶠ N : ℕ in atTop, 0 < D N := by
    filter_upwards [hgood] with N ⟨h4, hK1, hN1⟩
    have hKpos : (0 : ℝ) < J N := by exact_mod_cast hK1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    exact lt_of_lt_of_le (by positivity) (hDlow N h4)
  have hreal : Tendsto (fun N => C N / D N) atTop (nhds ((u : ℝ) - l)) := by
    rw [tendsto_order]; constructor
    · intro a ha
      obtain ⟨r, hr1, h3⟩ := hpick (((u : ℝ) - l) - a) (by linarith)
      filter_upwards [(herr r).eventually (gt_mem_nhds (half_pos (show 0 < ((u : ℝ) - l) - a by linarith))),
        hDpos] with N hN hD
      obtain ⟨h1, -⟩ := lowSites_sandwich hA J hr1 N hl hlu hu
      rw [lt_div_iff₀ hD]
      have := (div_lt_iff₀ hD).1 hN
      have := mul_lt_mul_of_pos_right h3 hD
      simp only [hCdef, hDdef, hSEdef] at *
      nlinarith
    · intro b hb
      obtain ⟨r, hr1, h3⟩ := hpick (b - ((u : ℝ) - l)) (by linarith)
      filter_upwards [(herr r).eventually (gt_mem_nhds (half_pos (show 0 < b - ((u : ℝ) - l) by linarith))),
        hDpos] with N hN hD
      obtain ⟨-, h2⟩ := lowSites_sandwich hA J hr1 N hl hlu hu
      rw [div_lt_iff₀ hD]
      have := (div_lt_iff₀ hD).1 hN
      have := mul_lt_mul_of_pos_right h3 hD
      simp only [hCdef, hDdef, hSEdef] at *
      nlinarith
  rw [Rat.isEmbedding_coe_real.tendsto_nhds_iff]
  convert hreal using 1
  · ext N; simp [hCdef, hDdef]
  · push_cast; rfl

end Twist

end NormalNumbers.ConjecturePoolDigits
