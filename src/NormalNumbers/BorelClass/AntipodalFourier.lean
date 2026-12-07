/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.GenericFourier

/-! # A finite Fourier certificate from antipodal phase bins

The certificate retains every observation and mode. It uses rational
root enclosures and counts in 32 equal phase bins; no floating-point
trigonometric evaluation enters its soundness theorem.
-/

namespace NormalNumbers.BorelClass.AntipodalFourier

open NormalNumbers DecayAeNormal AffineFourier
open scoped BigOperators

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

lemma norm_ee_sub_le (s t : ℝ) : ‖ee s - ee t‖ ≤ 8 * |s - t| := by
  have he : ee s - ee t = (ee (s - t) - 1) * ee t := by
    rw [sub_mul, one_mul, ← ee_add, sub_add_cancel]
  rw [he, norm_mul, norm_ee, mul_one]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
  have hz : ee (s - t) = Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [hz]
  apply hh.trans
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num only [Nat.abs_ofNat]
  nlinarith [Real.pi_lt_four, abs_nonneg (s - t)]

lemma ee_half : ee (1 / 2) = -1 := by
  unfold ee
  convert Complex.exp_pi_mul_I using 1 <;> push_cast <;> ring

lemma ee_bin_antipodal (j : ℕ) : ee ((j + 16 : ℕ) / (32 : ℝ)) = -ee (j / 32) := by
  have he : ((j + 16 : ℕ) : ℝ) / 32 = (j : ℝ) / 32 + 1 / 2 := by push_cast; ring
  rw [he, ee_add, ee_half, mul_neg_one]

/-- The unpaired mass after cancelling opposite bins. -/
def imbalance (l : List ℕ) : ℕ :=
  ((List.range 16).map fun j => Int.natAbs ((l.count j : ℤ) - l.count (j + 16))).sum

lemma sum_bins_eq (l : List ℕ) (hl : ∀ j ∈ l, j < 32) :
    (l.map fun (j : ℕ) => ee ((j : ℝ) / 32)).sum =
      ∑ j ∈ Finset.range 32, (l.count j : ℂ) * ee (j / 32) := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (hl j (List.mem_toFinset.mp hj))
  · intro j _ hj
    simp [List.count_eq_zero_of_not_mem (fun h => hj (List.mem_toFinset.mpr h))]

lemma norm_sum_bins_le (l : List ℕ) (hl : ∀ j ∈ l, j < 32) :
    ‖(l.map fun (j : ℕ) => ee ((j : ℝ) / 32)).sum‖ ≤ (imbalance l : ℝ) := by
  rw [sum_bins_eq l hl, show 32 = 16 + 16 from rfl, Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  have he (j : ℕ) : (l.count j : ℂ) * ee (j / 32) +
      (l.count (16 + j) : ℂ) * ee ((16 + j : ℕ) / (32 : ℝ)) =
      (((l.count j : ℤ) - l.count (j + 16) : ℤ) : ℂ) * ee (j / 32) := by
    rw [Nat.add_comm 16 j, ee_bin_antipodal]
    push_cast
    ring
  simp_rw [he]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_ee, mul_one, Complex.norm_intCast]
  have heq : (imbalance l : ℝ) =
      ∑ j ∈ Finset.range 16, |(l.count j : ℝ) - l.count (j + 16)| := by
    simp only [imbalance, Nat.cast_list_sum, List.map_map]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simp [Function.comp_def, Nat.cast_natAbs]
  rw [heq]
  simp

/-- Soundness of a rational phase-bin certificate for one finite sum. -/
theorem norm_sum_le_of_bins (t : ℕ → ℝ) (k : ℕ → ℕ) (N : ℕ) (eps : ℝ)
    (hk : ∀ n < N, k n < 32)
    (hclose : ∀ n < N, ‖ee (t n) - ee (k n / 32)‖ ≤ eps) :
    ‖∑ n ∈ Finset.range N, ee (t n)‖ ≤
      (N : ℝ) * eps + imbalance ((List.range N).map k) := by
  let l := (List.range N).map k
  have hl : ∀ j ∈ l, j < 32 := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hj
    exact hk n (List.mem_range.mp hn)
  have hbins := norm_sum_bins_le l hl
  have he : (l.map fun (j : ℕ) => ee ((j : ℝ) / 32)).sum =
      ∑ n ∈ Finset.range N, ee (k n / 32) := by
    dsimp [l]
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  rw [he] at hbins
  have herr : ‖∑ n ∈ Finset.range N, (ee (t n) - ee (k n / 32))‖ ≤
      (N : ℝ) * eps := by
    apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (fun n hn => hclose n (Finset.mem_range.mp hn))).trans_eq
      (by simp)
  rw [Finset.sum_sub_distrib] at herr
  have ht := norm_add_le
    ((∑ n ∈ Finset.range N, ee (t n)) - (∑ n ∈ Finset.range N, ee (k n / 32)))
    (∑ n ∈ Finset.range N, ee (k n / 32))
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add herr hbins)

/-- The dyadic approximation is ten bits deeper than the observation horizon. -/
def phaseCode (m h n : ℕ) : ℕ := h * m * 2 ^ n * 32 / 2 ^ 522

def samples (m h : ℕ) : List ℕ :=
  (List.range 512).map fun n => phaseCode m h n % 32

lemma ee_code_mod (q : ℕ) : ee ((q : ℝ) / 32) = ee ((q % 32 : ℕ) / (32 : ℝ)) := by
  have he : (q : ℝ) / 32 = (q % 32 : ℕ) / (32 : ℝ) + (q / 32 : ℕ) := by
    have hh : ((q % 32 : ℕ) : ℝ) + 32 * (q / 32 : ℕ) = q := by
      exact_mod_cast Nat.mod_add_div q 32
    linarith
  rw [he, ee_add]
  have hh : ee ((q / 32 : ℕ) : ℝ) = 1 := by
    exact_mod_cast ee_intCast (q / 32)
  rw [hh, mul_one]

lemma phase_close {m h n : ℕ} {x : ℝ} (hh : h ≤ 4) (hn : n < 512)
    (hlo : (m : ℝ) ≤ 2 ^ 522 * x) (hhi : 2 ^ 522 * x ≤ m + 1) :
    ‖ee ((h : ℝ) * 2 ^ n * x) - ee ((phaseCode m h n % 32 : ℕ) / (32 : ℝ))‖ ≤
      9 / 32 := by
  let D : ℝ := 2 ^ 522
  let c : ℝ := h * 2 ^ n
  let k : ℝ := phaseCode m h n
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcD : c ≤ D / 256 := by
    have hn' : (2 : ℝ) ^ n ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) hn.le
    have hh' : (h : ℝ) ≤ 4 := by exact_mod_cast hh
    calc
      c ≤ 4 * (2 : ℝ)^512 := mul_le_mul hh' hn' (by positivity) (by norm_num)
      _ = D / 256 := by norm_num [D]
  have hdiv : k * D ≤ 32 * c * m := by
    have := Nat.div_mul_le_self (h * m * 2^n * 32) (2^522)
    have hr : (phaseCode m h n : ℝ) * (2:ℝ)^522 ≤
        (h:ℝ) * m * 2^n * 32 := by exact_mod_cast this
    dsimp [k, D, c]
    nlinarith [hr]
  have hdiv' : 32 * c * m ≤ (k + 1) * D := by
    have := Nat.lt_mul_div_succ (h * m * 2^n * 32) (by positivity : 0 < 2^522)
    have hr : (h:ℝ) * m * 2^n * 32 <
        (2:ℝ)^522 * ((phaseCode m h n : ℝ) + 1) := by exact_mod_cast this
    dsimp [k, D, c]
    nlinarith [hr]
  have hl : c * m ≤ D * (c * x) := by nlinarith [mul_le_mul_of_nonneg_left hlo hc]
  have hu : D * (c * x) ≤ c * m + c := by
    nlinarith [mul_le_mul_of_nonneg_left hhi hc]
  have hlo' : 0 ≤ c * x - k / 32 := by nlinarith
  have hhi' : c * x - k / 32 ≤ 9 / 256 := by nlinarith
  rw [← ee_code_mod]
  apply (norm_ee_sub_le _ _).trans
  change 8 * |c * x - k / 32| ≤ _
  rw [abs_of_nonneg hlo']
  linarith only [hhi']

/-- A finite, executable inequality implies an actual Fourier estimate. -/
@[blueprint (title := "Antipodal integer histograms certify finite binary Fourier bounds")]
theorem mean_lt_half_of_certificate {m h : ℕ} {x : ℝ}
    (hh : h ≤ 4) (hlo : (m : ℝ) ≤ 2 ^ 522 * x) (hhi : 2 ^ 522 * x ≤ m + 1)
    (hcert : imbalance (samples m h) ≤ 100) :
    ‖fourierMean (orbit 2 x) (h : ℤ) 512‖ < 1 / 2 := by
  have hs := norm_sum_le_of_bins (fun n => (h : ℝ) * 2^n * x)
    (fun n => phaseCode m h n % 32) 512 (9/32)
    (fun n _ => Nat.mod_lt _ (by norm_num)) (fun n hn => phase_close hh hn hlo hhi)
  have hb : (imbalance (samples m h) : ℝ) ≤ 100 := by exact_mod_cast hcert
  rw [fourierMean_orbit_eq_rawMean, rawMean, norm_div, Complex.norm_natCast]
  norm_num only [Int.cast_natCast, Nat.cast_ofNat]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 512)).mpr
  change _ ≤ (512 : ℝ) * (9 / 32) + (imbalance (samples m h) : ℝ) at hs
  linarith only [hs, hb]

/-- Complete classification of roots in the cubic height-one coefficient box.
No irreducibility filter is used, so reducible representatives are covered. -/
theorem cubic_height_one_classify
    (a b c e : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (he : |e| ≤ 1)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : (a : ℝ)*x^3 + (b : ℝ)*x^2 + (c : ℝ)*x + e = 0) :
    x^2 + x - 1 = 0 ∨ x^3 + x^2 - 1 = 0 ∨
      x^3 + x - 1 = 0 ∨ x^3 + x^2 + x - 1 = 0 := by
  have hx2 : 0 < x^2 := sq_pos_of_pos hx0
  have hx3 : 0 < x^3 := pow_pos hx0 3
  have h21 : x^2 < x := by nlinarith
  have h32 : x^3 < x^2 := by nlinarith [mul_pos hx0 (sub_pos.mpr h21)]
  have hspecial : 0 < x^3 - x^2 - x + 1 := by
    have := mul_pos (sq_pos_of_pos (sub_pos.mpr hx1)) (show 0 < x + 1 by linarith)
    nlinarith
  have hzero : e = 0 → (a : ℝ)*x^2 + (b : ℝ)*x + c = 0 := by
    intro he0
    subst e
    have hz : x * ((a : ℝ)*x^2 + (b : ℝ)*x + c) = 0 := by
      calc
        _ = (a : ℝ)*x^3 + (b : ℝ)*x^2 + (c : ℝ)*x + (0 : ℤ) := by push_cast; ring
        _ = 0 := hroot
    exact (mul_eq_zero.mp hz).resolve_left hx0.ne'
  rcases abs_le.mp ha with ⟨ha0, ha1⟩
  rcases abs_le.mp hb with ⟨hb0, hb1⟩
  rcases abs_le.mp hc with ⟨hc0, hc1⟩
  rcases abs_le.mp he with ⟨he0, he1⟩
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;>
    norm_num at * <;>
    first | (exfalso; nlinarith) | (left; nlinarith) | (right; left; nlinarith) |
      (right; right; left; nlinarith) | (right; right; right; nlinarith)

def rootForm (i : Fin 4) (x : ℝ) : ℝ :=
  match i with
  | 0 => x^2 + x - 1
  | 1 => x^3 + x^2 - 1
  | 2 => x^3 + x - 1
  | 3 => x^3 + x^2 + x - 1

/-- Certified lower dyadic endpoints, denominator `2^522`. -/
def numerator : Fin 4 → ℕ
  | 0 => 8485356559702931444641307905774194344404255618966517888359165748257702015162301169226071045665779611501255547594363994535848723395541611583041232297199721409
  | 1 => 10364164873870303597522986268806944284111177890072150374415915388790129222183647034311581654121122023728667251763047635517813440234094102981014267044705468648
  | 2 => 9368084622321289521886019714249676169885019927515890416619619931342290202607839842799861967202375399661328208196153791988888523357393193633245617397126185731
  | 3 => 7464630124334574348878858278173438338705265619164325218081841156421754123889422119238123070646044007890152583362731040737495627112824077736401878225282713135

lemma rootForm_strictMono (i : Fin 4) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    rootForm i x < rootForm i y := by
  have h2 := pow_lt_pow_left₀ hxy hx (by decide : 2 ≠ 0)
  have h3 := pow_lt_pow_left₀ hxy hx (by decide : 3 ≠ 0)
  fin_cases i <;> dsimp [rootForm] <;> linarith

lemma enclosure_signs (i : Fin 4) :
    rootForm i ((numerator i : ℝ) / 2^522) ≤ 0 ∧
      0 ≤ rootForm i (((numerator i : ℝ) + 1) / 2^522) := by
  fin_cases i <;> norm_num [rootForm, numerator]

lemma enclosure {i : Fin 4} {x : ℝ} (hx : 0 ≤ x) (hf : rootForm i x = 0) :
    (numerator i : ℝ) ≤ 2^522 * x ∧ 2^522 * x ≤ numerator i + 1 := by
  have hlo : (numerator i : ℝ) / 2^522 ≤ x := by
    by_contra hh
    have hh' := rootForm_strictMono i hx (lt_of_not_ge hh)
    have := (enclosure_signs i).1
    linarith
  have hhi : x ≤ ((numerator i : ℝ) + 1) / 2^522 := by
    by_contra hh
    have hh' := rootForm_strictMono i (by positivity) (lt_of_not_ge hh)
    have := (enclosure_signs i).2
    linarith
  constructor
  · have := (div_le_iff₀ (by positivity : (0:ℝ) < 2^522)).mp hlo
    nlinarith
  · have := (le_div_iff₀ (by positivity : (0:ℝ) < 2^522)).mp hhi
    nlinarith

/-- Each branch checks 512 explicit observations, never a function space. -/
lemma histogram_certificates (i : Fin 4) (h : ℕ) (h0 : 1 ≤ h) (h4 : h ≤ 4) :
    imbalance (samples (numerator i) h) ≤ 100 := by
  fin_cases i <;> interval_cases h <;> decide

lemma form_mean_lt_half {i : Fin 4} {x : ℝ} (hx : 0 ≤ x)
    (hf : rootForm i x = 0) {h : ℕ} (h0 : 1 ≤ h) (h4 : h ≤ 4) :
    ‖fourierMean (orbit 2 x) (h : ℤ) 512‖ < 1 / 2 := by
  have he := enclosure hx hf
  exact mean_lt_half_of_certificate h4 he.1 he.2 (histogram_certificates i h h0 h4)

lemma exists_form_of_mem {x : ℝ}
    (hx : x ∈ GenericAffine.badPoints (fun _ => False) 3 1) :
    ∃ i : Fin 4, rootForm i x = 0 := by
  obtain ⟨f, hf, hd, hcoeff, hroot⟩ := hx.2.2.2.2
  have he : f = ∑ i ∈ Finset.range 4, Polynomial.C (f.coeff i) * Polynomial.X^i :=
    f.as_sum_range_C_mul_X_pow' (by omega)
  have hne : f.coeff 3 ≠ 0 ∨ f.coeff 2 ≠ 0 ∨ f.coeff 1 ≠ 0 ∨ f.coeff 0 ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hf
    rw [he]
    simp [Finset.sum_range_succ, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]
  have hval : (f.coeff 3 : ℝ)*x^3 + (f.coeff 2 : ℝ)*x^2 +
      (f.coeff 1 : ℝ)*x + f.coeff 0 = 0 := by
    rw [Polynomial.aeval_eq_sum_range' (by omega : f.natDegree < 4)] at hroot
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      zsmul_eq_mul, mul_one] at hroot
    linarith only [hroot]
  rcases cubic_height_one_classify _ _ _ _ (hcoeff 3) (hcoeff 2) (hcoeff 1) (hcoeff 0)
    hne x hx.2.1 hx.2.2.1 hval with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

lemma norm_fourierMean_neg (b : ℕ) (x : ℝ) (h : ℤ) (N : ℕ) :
    ‖fourierMean (orbit b x) (-h) N‖ = ‖fourierMean (orbit b x) h N‖ := by
  simp only [fourierMean_orbit_eq_rawMean]
  have he : rawMean b x (-h) N = (starRingEnd ℂ) (rawMean b x h N) := by
    simp only [rawMean, map_div₀, map_sum, conj_ee, map_natCast, Int.cast_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring
  rw [he]
  exact Complex.norm_conj _

/-- The full nonzero signed mode union, on every root represented in the box. -/
@[blueprint (title := "Every cubic height-one root has small Fourier mean at horizon 512 in modes one through four")]
theorem height_one_mean_lt_half {x : ℝ}
    (hx : x ∈ GenericAffine.badPoints (fun _ => False) 3 1)
    (h : ℤ) (hh : h ≠ 0) (hR : h.natAbs ≤ 4) :
    ‖fourierMean (orbit 2 x) h 512‖ < 1 / 2 := by
  obtain ⟨i, hi⟩ := exists_form_of_mem hx
  cases h with
  | ofNat k =>
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro hk; subst k; exact hh rfl)
    exact form_mean_lt_half hx.2.1.le hi hk hR
  | negSucc k =>
    change ‖fourierMean (orbit 2 x) (-((k+1 : ℕ) : ℤ)) 512‖ < _
    rw [norm_fourierMean_neg]
    exact form_mean_lt_half hx.2.1.le hi (by omega) hR

/-- This is an actual estimate of the distinct-root finite statistic, not a
conditional reduction or a count of polynomial representatives. -/
@[blueprint (title := "The cubic height-one Fourier exception set is empty at horizon 512 and radius four")]
theorem fourierBadPoints_empty :
    GenericFourier.fourierBadPoints 2 3 512 4 (1/2) 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, h, hh, hR, hdev⟩
  exact (not_le_of_gt (height_one_mean_lt_half hx h hh hR)) hdev

theorem fourierBadPoints_card_zero :
    (GenericFourier.fourierBadPoints 2 3 512 4 (1/2) 1).ncard = 0 := by
  rw [fourierBadPoints_empty]
  simp

/-- The ambient family is nonempty: the inverse golden ratio is a genuine
irrational quadratic of coefficient height one. -/
theorem golden_mem : Real.goldenRatio - 1 ∈
    GenericAffine.badPoints (fun _ => False) 3 1 := by
  refine ⟨Real.goldenRatio_irrational.sub_ratCast 1, ?_, ?_, by simp, ?_⟩
  · linarith [Real.one_lt_goldenRatio]
  · linarith [Real.goldenRatio_lt_two]
  refine ⟨Polynomial.X^2 + Polynomial.X - 1, ?_, ?_, ?_, ?_⟩
  · intro he
    have := congrArg (fun f : Polynomial ℤ => f.coeff 2) he
    norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at this
  · compute_degree <;> norm_num
  · intro j
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> norm_num <;> omega
  · simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, map_one]
    nlinarith [Real.goldenRatio_sq]

/-- Known-false control on the same nonempty algebraic family and horizon. -/
@[blueprint (title := "The constant-radix control fails the identical finite Fourier test")]
theorem fourierBadPoints_one_nonempty :
    (GenericFourier.fourierBadPoints 1 3 512 4 (1/2) 1).Nonempty := by
  refine ⟨Real.goldenRatio - 1, golden_mem, 1, by norm_num, by norm_num, ?_⟩
  rw [GenericFourier.norm_fourierMean_base_one _ _ (by norm_num)]
  norm_num

/-- Executable control: zero phases cannot pass the histogram certificate. -/
theorem zero_histogram_fails : ¬ imbalance (samples 0 1) ≤ 100 := by decide

/-- Each of the four increasing forms has at most one root in `(0,1)`. -/
theorem card_roots_le_four :
    (GenericAffine.badPoints (fun _ => False) 3 1).ncard ≤ 4 := by
  classical
  let key : ℝ → Fin 4 := fun x =>
    if hx : x ∈ GenericAffine.badPoints (fun _ => False) 3 1
      then Classical.choose (exists_form_of_mem hx) else 0
  have hkey (x : ℝ) (hx : x ∈ GenericAffine.badPoints (fun _ => False) 3 1) :
      rootForm (key x) x = 0 := by
    dsimp [key]
    rw [dif_pos hx]
    exact Classical.choose_spec (exists_form_of_mem hx)
  have hh : (GenericAffine.badPoints (fun _ => False) 3 1).ncard ≤
      (Set.univ : Set (Fin 4)).ncard := by
    apply Set.ncard_le_ncard_of_injOn key (fun _ _ => Set.mem_univ _) _ Set.finite_univ
    intro x hx y hy hxy
    have hrx := hkey x hx
    have hry := hkey y hy
    rw [← hxy] at hry
    rcases lt_trichotomy x y with h | h | h
    · have := rootForm_strictMono (key x) hx.2.1.le h
      linarith
    · exact h
    · have := rootForm_strictMono (key x) hy.2.1.le h
      linarith
  simpa using hh

/-- An upper estimate for the full distinct-root/mode second moment at the
certified box, including all eight signed modes. -/
@[blueprint (title := "The full cubic height-one Fourier second moment is at most eight")]
theorem full_moment_le_eight :
    (∑ h ∈ AffineSecondMoment.modes 4, AffineSecondMoment.moment
      (GenericAffine.badPoints_finite (fun _ => False) 3 1).toFinset 2 512 h) ≤ 8 := by
  classical
  let S := (GenericAffine.badPoints_finite (fun _ => False) 3 1).toFinset
  have hc : (S.card : ℝ) ≤ 4 := by
    have he : S.card = (GenericAffine.badPoints (fun _ => False) 3 1).ncard := by
      exact (Set.ncard_eq_toFinset_card _ (GenericAffine.badPoints_finite (fun _ => False) 3 1)).symm
    rw [he]
    exact_mod_cast card_roots_le_four
  have hm (h : ℤ) (hh : h ∈ AffineSecondMoment.modes 4) :
      AffineSecondMoment.moment S 2 512 h ≤ 1 := by
    have hmode := (AffineSecondMoment.mem_modes 4 h).mp hh
    have hbound : ∀ x ∈ S, ‖fourierMean (orbit 2 x) h 512‖^2 ≤ (1/4 : ℝ) := by
      intro x hx
      have hmem : x ∈ GenericAffine.badPoints (fun _ => False) 3 1 := by simpa [S] using hx
      have hlt := height_one_mean_lt_half hmem h hmode.1 hmode.2
      nlinarith [norm_nonneg (fourierMean (orbit 2 x) h 512)]
    have hs := Finset.sum_le_sum hbound
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    change (∑ x ∈ S, ‖fourierMean (orbit 2 x) h 512‖^2) ≤ 1
    linarith only [hs, hc]
  calc
    _ ≤ ∑ _h ∈ AffineSecondMoment.modes 4, (1 : ℝ) := Finset.sum_le_sum hm
    _ = 8 := by norm_num [AffineSecondMoment.modes]

end NormalNumbers.BorelClass.AntipodalFourier
