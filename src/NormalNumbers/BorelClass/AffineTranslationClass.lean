/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineTranslationBoundary

/-!
# The entire rational-translation class at the primitive height boundary

Below twice the leading coefficient of `a*x²+x-1`, all rational translates
in the height box lie on the grid `x+k/a`, with `a ∣ k*(k-1)`. Thus the
entire incomplete class, not just a chosen completed orbit, is synchronized
at modes divisible by `a`. For prime `a` the class is exactly a pair.
These are signed identities for a subfamily, never lower bounds for the
full coefficient sum. Time cancellation and cancellation between classes
remain open.
-/

namespace NormalNumbers.BorelClass.AffineTranslationClass

open NormalNumbers AffineHeight AffineFourier AffineSecondMoment AffineLag
  AffineThirds AffineTranslationBoundary RadicalDerivative DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The full rational-translation equivalence class inside the actual height box. -/
noncomputable def translationClass (H : ℕ) (x : ℝ) : Finset ℝ :=
  (roots H).filter fun y => ∃ r : ℚ, y = x + r

theorem mem_translationClass {H : ℕ} {x y : ℝ} :
    y ∈ translationClass H x ↔ y ∈ roots H ∧ ∃ r : ℚ, y = x + r := by
  simp [translationClass]

/-- The integral equations determine a smaller grid than the linear
coefficient equation alone (which only gives denominator `2*a`). -/
theorem integral_shift {a B C p q : ℤ} (hq : q ≠ 0)
    (hL : q * (B - 1) + 2 * a * p = 0)
    (hK : a * p ^ 2 + B * p * q + C * q ^ 2 + q ^ 2 = 0) :
    ∃ k : ℤ, a * p = q * k ∧ a * (C + 1) = k * (k - 1) := by
  have hd : B ^ 2 = 1 + 4 * a * (C + 1) := by
    have he : q ^ 2 * (B ^ 2 - 1 - 4 * a * (C + 1)) = 0 := by
      linear_combination (q * (B - 1) + 2 * a * p + 2 * q) * hL - 4 * a * hK
    have := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq)
    linarith
  have hodd : Odd B := by
    apply (Int.odd_pow' (by decide : 2 ≠ 0)).mp
    exact ⟨2 * a * (C + 1), by linarith [hd]⟩
  obtain ⟨z, hz⟩ := hodd
  rw [hz] at hL hd
  refine ⟨-z, ?_, ?_⟩
  · nlinarith [hL]
  · nlinarith [hd]

/-- A rational translate that stays below twice the leading height lies on
the `1/a` grid, and its grid index is an idempotent modulo `a`. -/
@[blueprint (title := "Incomplete boundary translation classes lie on an idempotent grid")]
theorem mem_class_grid {H : ℕ} {a : ℤ} {x y : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hy : y ∈ translationClass H x) :
    ∃ k : ℤ, y = x + (k : ℝ) / a ∧ a ∣ k * (k - 1) := by
  obtain ⟨hy, r, rfl⟩ := mem_translationClass.mp hy
  have hq : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : (r : ℝ) = (r.num : ℝ) / r.den := by
    exact_mod_cast r.num_div_den.symm
  rw [he] at hy ⊢
  obtain ⟨B, C, hs⟩ := same_leading_of_mem_roots hx ha hq hH hr hy
  obtain ⟨hL, hK⟩ := same_leading_coefficients hx ha.ne' hq hr hs
  obtain ⟨k, hk, hc⟩ := integral_shift hq hL hK
  refine ⟨k, ?_, ⟨C + 1, hc.symm⟩⟩
  congr 1
  apply (div_eq_div_iff (by exact_mod_cast hq) (by exact_mod_cast ha.ne')).mpr
  exact_mod_cast (show r.num * a = k * r.den by nlinarith [hk])

/-- No coefficient cancellation is available inside a boundary translation
class at a mode divisible by its leading coefficient. -/
theorem phase_eq {H : ℕ} {a : ℤ} {x y : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hy : y ∈ translationClass H x) (t : ℤ) :
    ee (((a * t : ℤ) : ℝ) * y) = ee (((a * t : ℤ) : ℝ) * x) := by
  obtain ⟨k, rfl, hk⟩ := mem_class_grid hx ha hH hr hy
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : ((a * t : ℤ) : ℝ) * (x + (k : ℝ) / a) =
      ((a * t : ℤ) : ℝ) * x + ((t * k : ℤ) : ℝ) := by
    push_cast
    field_simp
    <;> ring
  rw [he, ee_add, ee_intCast, mul_one]

@[blueprint (title := "The full incomplete rational class is resonant at leading-coefficient modes")]
theorem rootSum_class {H : ℕ} {a : ℤ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0) (t : ℤ) :
    rootSum (translationClass H x) (a * t : ℤ) =
      (translationClass H x).card * ee (((a * t : ℤ) : ℝ) * x) := by
  unfold rootSum
  calc
    _ = ∑ _y ∈ translationClass H x, ee (((a * t : ℤ) : ℝ) * x) :=
      Finset.sum_congr rfl (fun y hy => phase_eq hx ha hH hr hy t)
    _ = _ := by simp

theorem norm_rootSum_class {H : ℕ} {a : ℤ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0) (t : ℤ) :
    ‖rootSum (translationClass H x) (a * t : ℤ)‖ = (translationClass H x).card := by
  rw [rootSum_class hx ha hH hr, norm_mul, Complex.norm_natCast, norm_ee, mul_one]

/-- The time sum is retained exactly. Any saving for this entire class
must come from the single representative's time sum. -/
@[blueprint (title := "Boundary-class lag cancellation reduces exactly to the representative time sum")]
theorem lagSum_class {H : ℕ} {a : ℤ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0) (b N T d : ℕ) (h : ℤ) :
    lagSum (translationClass H x) b N T (a * h) d =
      (translationClass H x).card * lagSum {x} b N T (a * h) d := by
  unfold lagSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he := rootSum_class hx ha hH hr
    (h * ((b : ℤ) ^ (T + n + d) - (b : ℤ) ^ (T + n)))
  have heq : ((a * h : ℤ) : ℝ) *
      ((b : ℝ) ^ (T + n + d) - (b : ℝ) ^ (T + n)) =
      ((a * (h * ((b : ℤ) ^ (T + n + d) - (b : ℤ) ^ (T + n))) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, he]
  simp [rootSum]

/-- Resonance can come from the lag, with mode fixed at one. Thus the
coherence is visible even when the permitted modes are much smaller than
the coefficient height. Both time and coefficient signs are retained. -/
@[blueprint (title := "Incomplete boundary classes synchronize at resonant lags without increasing the mode")]
theorem lagSum_class_of_resonance {H : ℕ} {a : ℤ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0) (b N T d : ℕ) (h : ℤ)
    (hd : a ∣ h * ((b : ℤ) ^ d - 1)) :
    lagSum (translationClass H x) b N T h d =
      (translationClass H x).card * lagSum {x} b N T h d := by
  obtain ⟨t, ht⟩ := hd
  have htR : (h : ℝ) * ((b : ℝ) ^ d - 1) = (a : ℝ) * t := by
    exact_mod_cast ht
  unfold lagSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have heq : (h : ℝ) * ((b : ℝ) ^ (T + n + d) - (b : ℝ) ^ (T + n)) =
      ((a * (t * (b : ℤ) ^ (T + n)) : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    linear_combination (b : ℝ) ^ (T + n) * htR
  rw [heq, rootSum_class hx ha hH hr]
  simp [rootSum]

/-- A class coprime to the base has a resonant lag no larger than its
leading coefficient. The Fourier mode stays one, so this test lies inside
the growing short-lag windows of the affine consumer. -/
@[blueprint (title := "Every coprime boundary class has a mode-one resonant lag below its leading height")]
theorem exists_small_resonant_lag {H a b : ℕ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime b a)
    (hH : H < 2 * a) (hr : (a : ℝ) * x ^ 2 + x - 1 = 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ a ∧ ∀ N T : ℕ,
      lagSum (translationClass H x) b N T 1 d =
        (translationClass H x).card * lagSum {x} b N T 1 d := by
  refine ⟨Nat.totient a, Nat.totient_pos.mpr ha, Nat.totient_le a, ?_⟩
  intro N T
  apply lagSum_class_of_resonance hx (a := (a : ℤ)) (by exact_mod_cast ha)
    (by exact_mod_cast hH) (by exact_mod_cast hr)
  have hp : 1 ≤ b ^ Nat.totient a := one_le_pow₀ hb
  have hd : a ∣ b ^ Nat.totient a - 1 :=
    (Nat.modEq_iff_dvd' hp).mp (Nat.ModEq.pow_totient hab).symm
  have hz : (a : ℤ) ∣ ((b ^ Nat.totient a - 1 : ℕ) : ℤ) := by exact_mod_cast hd
  simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one, one_mul] using hz

lemma int_shift_eq_zero {u v : ℝ} {z : ℤ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (he : v = u + z) : z = 0 := by
  have hlo : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
  have hhi : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
  omega

/-- For prime leading coefficient the whole class consists of two nearby
roots, even though no complete nonresonant rational orbit exists. -/
@[blueprint (title := "Prime leading coefficients give an exact two-root boundary translation class")]
theorem translationClass_eq_pair {H : ℕ} {a : ℤ} {x : ℝ}
    (hx : Irrational x) (ha : 0 < a) (hp : Prime a)
    (haH : a ≤ H) (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hx0 : 0 < x) (hx1 : x + 1 / (a : ℝ) < 1) :
    translationClass H x = {x, x + 1 / (a : ℝ)} := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt haR
  have hi : (0 : ℝ) < 1 / a := one_div_pos.mpr haR
  have hxx : x < 1 := by linarith
  have hH1 : (1 : ℤ) ≤ H := by omega
  ext y
  constructor
  · intro hy
    obtain ⟨k, he, hk⟩ := mem_class_grid hx ha hH hr hy
    have hy' := (mem_roots H y).mp (mem_translationClass.mp hy).1
    rcases hp.dvd_or_dvd hk with hk | hk
    · obtain ⟨z, hz⟩ := hk
      have hey : y = x + z := by rw [he, hz]; push_cast; field_simp
      have hz0 := int_shift_eq_zero hx0 hxx hy'.2.1 hy'.2.2.1 hey
      simp [hey, hz0]
    · obtain ⟨z, hz⟩ := hk
      have hk' : k = a * z + 1 := by omega
      have hey : y = (x + 1 / (a : ℝ)) + z := by
        rw [he, hk']
        push_cast
        field_simp
        <;> ring
      have hz0 := int_shift_eq_zero (by positivity) hx1 hy'.2.1 hy'.2.2.1 hey
      simp [hey, hz0]
  · intro hy
    rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      apply mem_translationClass.mpr
      refine ⟨?_, 0, by simp⟩
      apply (mem_roots H x).mpr
      refine ⟨hx, hx0, hxx, by simp, a, 1, -1, ha.ne', ?_, ?_, ?_, ?_⟩
      · simpa [abs_of_pos ha] using haH
      · simpa using hH1
      · simpa using hH1
      · simpa [sub_eq_add_neg] using hr
    · have hy : y = x + 1 / (a : ℝ) := Finset.mem_singleton.mp hy
      subst y
      apply mem_translationClass.mpr
      refine ⟨?_, 1 / (a : ℚ), by push_cast; rfl⟩
      apply (mem_roots H _).mpr
      refine ⟨?_, by positivity, hx1, by simp, a, -1, -1, ha.ne', ?_, ?_, ?_, ?_⟩
      · simpa using hx.add_ratCast (1 / (a : ℚ))
      · simpa [abs_of_pos ha] using haH
      · simpa using hH1
      · simpa using hH1
      · have he : (a : ℝ) * (x + 1 / (a : ℝ)) ^ 2 -
            (x + 1 / (a : ℝ)) - 1 = (a : ℝ) * x ^ 2 + x - 1 := by
          field_simp
          <;> ring
        convert he.trans hr using 1 <;> ring

/-- A concrete class at the smallest boundary height; all rational
translates are covered by the equality, not just bounded denominators. -/
theorem smallRoot_zero_class :
    translationClass 7 (smallRoot 0) = {smallRoot 0, smallRoot 0 + 1 / 7} := by
  have hx := smallRoot_spec 0
  apply translationClass_eq_pair hx.1 (a := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  · simpa using hx.2.2.2
  · exact hx.2.1
  · linarith [hx.2.2.1]

theorem smallRoot_zero_card : (translationClass 7 (smallRoot 0)).card = 2 := by
  rw [smallRoot_zero_class]
  have hne : smallRoot 0 ≠ smallRoot 0 + 1 / 7 := by linarith
  simp [hne]

/-- Primality is essential: the coefficient ten has an extra half-translate. -/
theorem composite_control :
    smallRoot 1 + 1 / 2 ∈ translationClass 10 (smallRoot 1) ∧
      smallRoot 1 + 1 / 2 ∉ ({smallRoot 1, smallRoot 1 + 1 / 10} : Finset ℝ) := by
  have hx := smallRoot_spec 1
  constructor
  · apply mem_translationClass.mpr
    refine ⟨?_, 1 / 2, by norm_num⟩
    have hc := denominator_two_control 1 (by decide)
    have hf : Int.fract (smallRoot 1 + 1 / 2) = smallRoot 1 + 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2.1]⟩
    change Int.fract (smallRoot 1 + 1 / 2) ∈ roots 10 at hc
    rwa [hf] at hc
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro he <;> linarith

/-- A signed row control: the entire incomplete class has full norm at
mode seven and every observation time, in every natural base. -/
theorem smallRoot_zero_resonant (b s : ℕ) :
    ‖rootSum (translationClass 7 (smallRoot 0)) ((7 : ℝ) * b ^ s)‖ = 2 := by
  have hx := smallRoot_spec 0
  have he := norm_rootSum_class hx.1 (a := 7) (H := 7) (by norm_num)
    (by norm_num) (by simpa using hx.2.2.2) ((b : ℤ) ^ s)
  simpa [smallRoot_zero_card] using he

/-- At binary lag three, mode one already makes every member of the
entire class follow its representative's time sequence exactly. -/
theorem smallRoot_zero_lag_three (N T : ℕ) :
    lagSum (translationClass 7 (smallRoot 0)) 2 N T 1 3 =
      2 * lagSum {smallRoot 0} 2 N T 1 3 := by
  have hx := smallRoot_spec 0
  simpa [smallRoot_zero_card] using lagSum_class_of_resonance hx.1
    (a := 7) (H := 7) (by norm_num) (by norm_num)
    (by simpa using hx.2.2.2) 2 N T 3 1 (by norm_num)

/-- Scoped candidate: strict coefficient cancellation inside every entire
rational-translation class at every nonzero mode. This candidate is false;
no claim about the full root family or time cancellation is made. -/
def StrictClassCancellation : Prop :=
  ∀ H : ℕ, ∀ x ∈ roots H, ∀ h : ℤ, h ≠ 0 →
    ‖rootSum (translationClass H x) h‖ < (translationClass H x).card

theorem not_strictClassCancellation : ¬ StrictClassCancellation := by
  intro hc
  have hx : smallRoot 0 ∈ roots 7 := smallRoot_mem_roots 0 (by norm_num)
  have he := hc 7 (smallRoot 0) hx 7 (by norm_num)
  have hn := smallRoot_zero_resonant 2 0
  norm_num [smallRoot_zero_card] at he hn
  linarith

end NormalNumbers.BorelClass.AffineTranslationClass
