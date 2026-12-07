/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CrowdedK

/-!
# The ruler's third mark by geometry of numbers: `7/3` (per-cell geometry; assembly in `LatticeAssembly`)

Lane E, lap 31.

The proved mark is `ExceptionCountTwo.exceptionExponent_12_5` (`1 + 2 log₂ φ ≈ 2.389`, one
leading coefficient at a time).  The mark `2.1` rests on `CrowdedK.CrowdedKCount` (region R,
walled).  This file aims between them, at depth `n = κ h`, `2 < κ < 3`, with the polynomials of a
cell counted **jointly** in the lattice `ℤ³` and the error averaged over free cells by a union
count that never looks at the Cantor set.

For a dyadic cell of depth `n` let `S` be the primitive polynomials `(a, b, c)`, `a > 0`, of
height `≤ H` with an irrational root in the cell.  Then (paper, lap 31):

* **rank one:** `S` on a line holds one polynomial;
* **rank two:** `S` in a plane with primitive normal `ν = (p₁, p₂, q)`, `q > 0`: every member has
  `(a, b) ⟂ (q x² − p₁, q x − p₂)` (`plane_root_orth`), two members have
  `(a b' − a' b) A A' = a a' (x − x') (A A' − D')`, `A = q x − p₂`, `D' = p₂² − p₁ q`
  (`cross_slope_identity`), and `q ∣ a b' − a' b ≠ 0` (`plane_cross_dvd`), so the slopes `b/a` are
  `q/H²` apart (`slope_sep`) and the cell holds `≤ 1 + 2^-n H² (1 + |D'|/(q² d²))/q` members
  (`plane_card_le_far`, `d` the distance from `p₂/q` to the cell);
* **rank three:** at most `512 H² η` integer points of the body
  `{|a|, |b|, |c| ≤ H, |a t² + b t + c| ≤ η}` (`rank3_card_le`: the max-determinant triple, Cramer
  coordinates in `[-1, 1]`, 27 translates of a fundamental domain with `≤ D` points, `fund_card_le`).

The rank-two cells with `≥ E` members number `≲ H⁶ 2^-n τ / E³` (`τ` a divisor bound,
`card_divisors_pow_le`), so with `F = fib (n + 2)` free cells the exception count is
`≲ F (1 + H³ 2^-n) + F^(2/3) (H⁶ 2^-n τ)^(1/3)`.  At `κ = 9/4` both terms are below `H^(7/3)`.
The method's limit is `κ = 3/(2 − log₂ φ)`, exponent `3/(2 − log₂ φ) ≈ 2.2975`: exactly the cap
of `SecondMomentCap.secondMoment_cap`, here reached with no second moment.

**Weight.**  Calibration (no carry; runs in characteristic 2, cannot pass `3/2`).
-/

namespace NormalNumbers.BorelClass.LatticeMark

open NormalNumbers
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.CrowdedK

/-! ## The node -/

/-- **Node `SevenThirdsMark`: the lattice mark `7/3` — PROVED** by
`LatticeAssembly.sevenThirdsMark` (lap 32).  The exceptions of height `≤ H` number
`O(H^(7/3))`.

The proof follows the module docstring: the per-cell trichotomy and plane bounds
(`LatticeAssembly.cell_trichotomy`, `plane_cell_near`, `plane_cell_far`), the union count of
plane normals through the divisor bound (`normal_sum_le`, `bigCells_card_le`), and a layer cake
over the free cells at depth `⌈9h/4⌉ + 4` (`exceptions_le_lattice`).  Probe
`experiments/ruler_zero/probe31_lattice.py` (exact cells, `H ≤ 32`): no cell violates the rank-two
or rank-three bound; the slope separation is sharp, and the control with `q/4` in place of `q`
fails in 432, 510, 898 cells.

It improves `exceptionExponent_12_5` (`2.4`) and is implied by `EquidistributionMark` (`2.1`).
It cannot reach below `2.2975` by this method (`SecondMomentCap`). -/
def SevenThirdsMark : Prop := ExceptionExponent 7 3

/-! ## The divisor bound -/

theorem succ_pow_le_two_pow (e k : ℕ) : (e + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ e := by
  calc (e + 1) ^ k ≤ (e + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
    _ = k.factorial * (e + k).choose k := Nat.ascFactorial_eq_factorial_mul_choose e k
    _ ≤ k.factorial * 2 ^ (e + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ e := by rw [pow_add]; ring

theorem prime_pow_factor_le (k p e : ℕ) (hp : 2 ≤ p) :
    (e + 1) ^ k ≤ (if p < 2 ^ k then k.factorial * 2 ^ k else 1) * p ^ e := by
  split_ifs with h
  · calc (e + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ e := succ_pow_le_two_pow e k
      _ ≤ (k.factorial * 2 ^ k) * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)
  · push Not at h
    have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    calc (e + 1) ^ k ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left he k
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ e := Nat.pow_le_pow_left h e
      _ = 1 * p ^ e := (one_mul _).symm

/-- **The divisor bound.**  For every `k` the number of divisors satisfies `τ(m)^k ≤ C m`. -/
@[blueprint (title := "Divisor bound: tau(m)^k <= C m for every k")]
theorem card_divisors_pow_le (k : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ k ≤ C * m := by
  classical
  refine ⟨(k.factorial * 2 ^ k) ^ (2 ^ k), fun m hm => ?_⟩
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  set c : ℕ → ℕ := fun p => if p < 2 ^ k then k.factorial * 2 ^ k else 1 with hc
  have h1 : ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ k ≤
      ∏ p ∈ m.primeFactors, (c p * p ^ m.factorization p) :=
    Finset.prod_le_prod fun p hp =>
      prime_pow_factor_le k p _ (Nat.prime_of_mem_primeFactors hp).two_le
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm] at h1
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  have hM : 1 ≤ k.factorial * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc ∏ p ∈ m.primeFactors, c p
      = ∏ p ∈ m.primeFactors.filter (· < 2 ^ k), (k.factorial * 2 ^ k) := by
        rw [Finset.prod_filter]
    _ = (k.factorial * 2 ^ k) ^ (m.primeFactors.filter (· < 2 ^ k)).card := Finset.prod_const _
    _ ≤ (k.factorial * 2 ^ k) ^ (2 ^ k) := by
        apply Nat.pow_le_pow_right hM
        calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (Finset.range (2 ^ k)).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = 2 ^ k := Finset.card_range _

/-! ## Rank two: the polynomials of one plane -/

/-- A polynomial orthogonal to `(p₁, p₂, q)` with a root `x`: `(a, b) ⟂ (q x² − p₁, q x − p₂)`. -/
theorem plane_root_orth {a b c p₁ p₂ q : ℤ} {x : ℝ} (hν : a * p₁ + b * p₂ + c * q = 0)
    (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) :
    (a : ℝ) * (q * x ^ 2 - p₁) + b * (q * x - p₂) = 0 := by
  have h : ((a * p₁ + b * p₂ + c * q : ℤ) : ℝ) = 0 := by exact_mod_cast hν
  push_cast at h
  linear_combination (q : ℝ) * hx - h

/-- **The cross-slope identity.**  For two members of one plane with roots `x, x'`, with
`A = q x − p₂`, `D' = p₂² − p₁ q`:
`(a b' − a' b) A A' = a a' (x − x') (A A' − D')`. -/
theorem cross_slope_identity {a b a' b' p₁ p₂ q : ℝ} {x x' : ℝ}
    (h : a * (q * x ^ 2 - p₁) + b * (q * x - p₂) = 0)
    (h' : a' * (q * x' ^ 2 - p₁) + b' * (q * x' - p₂) = 0) :
    (a * b' - a' * b) * (q * x - p₂) * (q * x' - p₂) =
      a * a' * (x - x') * ((q * x - p₂) * (q * x' - p₂) - (p₂ ^ 2 - p₁ * q)) := by
  linear_combination (a * (q * x - p₂)) * h' - (a' * (q * x' - p₂)) * h

/-- **Two members of a primitive plane: `q ∣ a b' − a' b`.** -/
theorem plane_cross_dvd {a b c a' b' c' p₁ p₂ q : ℤ}
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0) :
    q ∣ a * b' - a' * b := by
  have hprim' : Int.gcd q (Int.gcd p₁ p₂) = 1 := by
    rw [← Int.gcd_assoc, Int.gcd_comm q p₁, Int.gcd_assoc, Int.gcd_comm q p₂]; exact hprim
  exact line_cross_dvd (A := q) (B := p₁) (C := p₂) (p₁ := c) (p₂ := a) (q := b) (p₁' := c')
    (p₂' := a') (q' := b') hprim' (by linear_combination h) (by linear_combination h')

/-- Two distinct primitive polynomials with positive leading coefficients are not proportional:
`a b' − a' b ≠ 0` once they share a plane with `q ≠ 0`. -/
theorem plane_cross_ne {a b c a' b' c' p₁ p₂ q : ℤ} (hq : q ≠ 0) (ha : 0 < a) (ha' : 0 < a')
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0)
    (hne : (a, b, c) ≠ (a', b', c')) : a * b' - a' * b ≠ 0 := by
  intro hab
  -- `c a' = c' a` from the plane equations
  have hc : (c * a' - c' * a) * q = 0 := by
    linear_combination a' * h - a * h' + p₂ * hab
  have hc' : c * a' = c' * a := by
    have := (mul_eq_zero.mp hc).resolve_right hq; linarith
  have hb : b * a' = b' * a := by linarith
  -- primitive and proportional with positive leading coefficients: equal
  obtain ⟨α, β, γ, hbz⟩ := bezout3' hp
  obtain ⟨α', β', γ', hbz'⟩ := bezout3' hp'
  have d1 : a ∣ a' := ⟨α * a' + β * b' + γ * c', by
    linear_combination (-a') * hbz + β * hb + γ * hc'⟩
  have d2 : a' ∣ a := ⟨α' * a + β' * b + γ' * c, by
    linear_combination (-a) * hbz' - β' * hb - γ' * hc'⟩
  have e3 : a = a' := Int.dvd_antisymm ha.le ha'.le d1 d2
  subst e3
  have e1 : b = b' := by
    have : (b - b') * a = 0 := by linear_combination hb
    have := (mul_eq_zero.mp this).resolve_right ha.ne'; linarith
  have e2 : c = c' := by
    have : (c - c') * a = 0 := by linear_combination hc'
    have := (mul_eq_zero.mp this).resolve_right ha.ne'; linarith
  exact hne (by rw [e1, e2])

/-- **Slope separation.**  Two distinct members of a primitive plane with `q > 0`, leading
coefficients in `(0, H]`, have slopes `b/a` at least `q/H²` apart. -/
@[blueprint (title := "Slopes of distinct members of a primitive plane are q/H^2 apart")]
theorem slope_sep {H : ℕ} {a b c a' b' c' p₁ p₂ q : ℤ} (hq : 0 < q) (ha : 0 < a) (ha' : 0 < a')
    (haH : a ≤ H) (haH' : a' ≤ H)
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1)
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0)
    (hne : (a, b, c) ≠ (a', b', c')) :
    (q : ℝ) / (H : ℝ) ^ 2 ≤ |(b : ℝ) / a - (b' : ℝ) / a'| := by
  have hd := plane_cross_dvd hprim h h'
  have hn := plane_cross_ne hq.ne' ha ha' hp hp' h h' hne
  have hqle : q ≤ |a * b' - a' * b| := by
    obtain ⟨m, hm⟩ := hd
    rw [hm, abs_mul, abs_of_pos hq]
    have : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
    have : 1 ≤ |m| := Int.one_le_abs this
    nlinarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haR' : (0 : ℝ) < a' := by exact_mod_cast ha'
  have hqR : (q : ℝ) ≤ |(a : ℝ) * b' - a' * b| := by exact_mod_cast hqle
  have hHa : (a : ℝ) * a' ≤ (H : ℝ) ^ 2 := by
    have h1 : (a : ℝ) ≤ H := by exact_mod_cast haH
    have h2 : (a' : ℝ) ≤ H := by exact_mod_cast haH'
    nlinarith
  have eq : (b : ℝ) / a - (b' : ℝ) / a' = -((a : ℝ) * b' - a' * b) / (a * a') := by
    field_simp; ring
  rw [eq, abs_div, abs_neg, abs_of_pos (mul_pos haR haR')]
  have hH0 : (0 : ℝ) < (H : ℝ) ^ 2 := lt_of_lt_of_le (mul_pos haR haR') hHa
  rw [div_le_div_iff₀ hH0 (mul_pos haR haR')]
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  nlinarith [abs_nonneg ((a : ℝ) * b' - a' * b)]

/-- **Separated reals in an interval.**  Points of `[s, s + L]`, `L ≥ 0`, pairwise at least `δ > 0` apart
number at most `L/δ + 1`. -/
theorem card_le_of_gap {ι : Type*} (S : Finset ι) (σ : ι → ℝ) {s L δ : ℝ} (hδ : 0 < δ)
    (hL0 : 0 ≤ L)
    (hmem : ∀ i ∈ S, s ≤ σ i ∧ σ i ≤ s + L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |σ i - σ j|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  classical
  let g : ι → ℕ := fun i => ⌊(σ i - s) / δ⌋₊
  have hinj : Set.InjOn g S := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i hi j hj hne
    have hi' := hmem i hi
    have hj' := hmem j hj
    have a0 : 0 ≤ (σ i - s) / δ := div_nonneg (by linarith) hδ.le
    have b0 : 0 ≤ (σ j - s) / δ := div_nonneg (by linarith) hδ.le
    have e1 := Nat.floor_le a0
    have e2 := Nat.lt_floor_add_one ((σ i - s) / δ)
    have e3 := Nat.floor_le b0
    have e4 := Nat.lt_floor_add_one ((σ j - s) / δ)
    have hg : (g i : ℝ) = g j := by exact_mod_cast hij
    simp only [g] at hg
    have : |(σ i - s) / δ - (σ j - s) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have : |σ i - σ j| < δ := by
      have e : (σ i - s) / δ - (σ j - s) / δ = (σ i - σ j) / δ := by ring
      rw [e, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
      exact this
    linarith
  have himg : S.image g ⊆ Finset.range (⌊L / δ⌋₊ + 1) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := hmem i hi
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hcard : S.card ≤ ⌊L / δ⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by simp)
  have : ((⌊L / δ⌋₊ + 1 : ℕ) : ℝ) ≤ L / δ + 1 := by
    push_cast; linarith [Nat.floor_le (div_nonneg hL0 hδ.le)]
  exact le_trans (by exact_mod_cast hcard) this

/-- **Slope difference.**  For two members of one plane with roots `x, x'` and `A = q x − p₂ ≠ 0`,
`A' ≠ 0`: `|b/a − b'/a'| ≤ |x − x'| (1 + |D'|/|A A'|)`. -/
theorem slope_diff_le {a b a' b' p₁ p₂ q x x' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hA : q * x - p₂ ≠ 0) (hA' : q * x' - p₂ ≠ 0)
    (h : a * (q * x ^ 2 - p₁) + b * (q * x - p₂) = 0)
    (h' : a' * (q * x' ^ 2 - p₁) + b' * (q * x' - p₂) = 0) :
    |b / a - b' / a'| ≤
      |x - x'| * (1 + |p₂ ^ 2 - p₁ * q| / |(q * x - p₂) * (q * x' - p₂)|) := by
  have key := cross_slope_identity h h'
  set A := q * x - p₂ with hAdef
  set A' := q * x' - p₂ with hA'def
  set D := p₂ ^ 2 - p₁ * q with hD
  have hAA : A * A' ≠ 0 := mul_ne_zero hA hA'
  have e : b / a - b' / a' = -((x - x') * (1 - D / (A * A'))) := by
    have e1 : b / a - b' / a' = -(a * b' - a' * b) / (a * a') := by field_simp; ring
    rw [e1]
    have e2 : (a * b' - a' * b) = a * a' * (x - x') * (A * A' - D) / (A * A') := by
      field_simp; linear_combination key
    rw [e2]; field_simp
  rw [e, abs_neg, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |1 - D / (A * A')| ≤ |1| + |D / (A * A')| := abs_sub _ _
    _ = 1 + |D| / |A * A'| := by rw [abs_one, abs_div]

/-- **The rank-two cell count (far form).**  Primitive polynomials with leading coefficient in
`(0, H]`, in one primitive plane `(p₁, p₂, q)`, `q > 0`, each with a root in `[lo, lo + w]` at
distance `≥ d > 0` from `p₂/q` (i.e. `|q x − p₂| ≥ q d`), number at most
`(H²/q) w (1 + |D'|/(q² d²)) + 1`, `D' = p₂² − p₁ q`. -/
@[blueprint (title := "Rank-two cell count: a plane holds at most 1 + (H^2/q) w (1 + |D'|/(q d)^2) members")]
theorem plane_card_le_far {H : ℕ} {p₁ p₂ q : ℤ} (hq : 0 < q)
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1) (S : Finset (ℤ × ℤ × ℤ)) (root : ℤ × ℤ × ℤ → ℝ)
    {lo w d : ℝ} (hw : 0 ≤ w) (hd : 0 < d)
    (hS : ∀ f ∈ S, 0 < f.1 ∧ f.1 ≤ H ∧ Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
      f.1 * p₁ + f.2.1 * p₂ + f.2.2 * q = 0 ∧
      (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0 ∧ lo ≤ root f ∧ root f ≤ lo + w ∧
      (q : ℝ) * d ≤ |(q : ℝ) * root f - p₂|) :
    (S.card : ℝ) ≤
      (H : ℝ) ^ 2 / q * (w * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / ((q : ℝ) ^ 2 * d ^ 2))) + 1 := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set L := w * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / ((q : ℝ) ^ 2 * d ^ 2)) with hL
  have hL0 : 0 ≤ L := by positivity
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨f₀, hf₀⟩ := hne
  have hH : (1 : ℝ) ≤ H := by
    obtain ⟨h1, h2, -⟩ := hS f₀ hf₀
    exact_mod_cast (show (1 : ℤ) ≤ H by omega)
  let σ : ℤ × ℤ × ℤ → ℝ := fun f => (f.2.1 : ℝ) / f.1
  have hdiff : ∀ f ∈ S, ∀ g ∈ S, |σ f - σ g| ≤ L := by
    intro f hf g hg
    obtain ⟨ha, -, -, hν, hx, hlo, hhi, hA⟩ := hS f hf
    obtain ⟨ha', -, -, hν', hx', hlo', hhi', hA'⟩ := hS g hg
    have hqd : 0 < (q : ℝ) * d := mul_pos hqR hd
    have hA0 : (q : ℝ) * root f - p₂ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hA; linarith
    have hA0' : (q : ℝ) * root g - p₂ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hA'; linarith
    have o := plane_root_orth hν hx
    have o' := plane_root_orth hν' hx'
    have hsd := slope_diff_le (a := (f.1 : ℝ)) (a' := (g.1 : ℝ)) (by exact_mod_cast ha.ne')
      (by exact_mod_cast ha'.ne') hA0 hA0' o o'
    refine hsd.trans ?_
    have hxx : |root f - root g| ≤ w := by rw [abs_le]; constructor <;> linarith
    have hprod : (q : ℝ) ^ 2 * d ^ 2 ≤ |((q : ℝ) * root f - p₂) * ((q : ℝ) * root g - p₂)| := by
      rw [abs_mul]
      have := mul_le_mul hA hA' hqd.le (abs_nonneg _)
      nlinarith
    have hfrac : |(p₂ : ℝ) ^ 2 - p₁ * q| / |((q : ℝ) * root f - p₂) * ((q : ℝ) * root g - p₂)| ≤
        |(p₂ : ℝ) ^ 2 - p₁ * q| / ((q : ℝ) ^ 2 * d ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    exact mul_le_mul hxx (by linarith) (by positivity) hw
  set s := (S.image σ).min' (Finset.image_nonempty.mpr ⟨f₀, hf₀⟩) with hs
  have hmem : ∀ f ∈ S, s ≤ σ f ∧ σ f ≤ s + L := by
    intro f hf
    have hmin : s ≤ σ f := Finset.min'_le _ _ (Finset.mem_image_of_mem σ hf)
    obtain ⟨g, hg, hgs⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image σ)
      (Finset.image_nonempty.mpr ⟨f₀, hf₀⟩))
    refine ⟨hmin, ?_⟩
    have := hdiff f hf g hg
    rw [← hs] at hgs
    rw [abs_le] at this
    linarith
  have hδ : (0 : ℝ) < q / (H : ℝ) ^ 2 := by positivity
  have hsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → q / (H : ℝ) ^ 2 ≤ |σ f - σ g| := by
    intro f hf g hg hfg
    obtain ⟨ha, haH, hp, hν, -⟩ := hS f hf
    obtain ⟨ha', haH', hp', hν', -⟩ := hS g hg
    have := slope_sep (H := H) (a := f.1) (b := f.2.1) (c := f.2.2) (a' := g.1) (b' := g.2.1)
      (c' := g.2.2) hq ha ha' haH haH' hprim hp hp' hν hν' (by simpa using hfg)
    show (q : ℝ) / (H : ℝ) ^ 2 ≤ |(f.2.1 : ℝ) / f.1 - (g.2.1 : ℝ) / g.1|
    exact this
  have hc := card_le_of_gap S σ hδ hL0 hmem hsep
  have e : L / (q / (H : ℝ) ^ 2) = (H : ℝ) ^ 2 / q * L := by
    have : (H : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [e] at hc
  exact hc

/-! ## Rank three: at most `162 H² η` points once the body has full rank -/

/-- The integer points of the body `{|a|, |b|, |c| ≤ H, |a t² + b t + c| ≤ η}`. -/
def bodyPoints (H : ℕ) (t η : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {f | |f.1| ≤ (H : ℤ) ∧ |f.2.1| ≤ (H : ℤ) ∧ |f.2.2| ≤ (H : ℤ) ∧
    |(f.1 : ℝ) * t ^ 2 + f.2.1 * t + f.2.2| ≤ η}

/-- The determinant of three integer triples. -/
def det3 (f g k : ℤ × ℤ × ℤ) : ℤ :=
  f.1 * (g.2.1 * k.2.2 - g.2.2 * k.2.1) - f.2.1 * (g.1 * k.2.2 - g.2.2 * k.1) +
    f.2.2 * (g.1 * k.2.1 - g.2.1 * k.1)

def vq (y : ℤ × ℤ × ℤ) : Fin 3 → ℚ := ![(y.1 : ℚ), (y.2.1 : ℚ), (y.2.2 : ℚ)]

theorem vq_mem (y : ℤ × ℤ × ℤ) :
    vq y ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin 3))) := by
  rw [AddSubgroup.mem_closure_range_iff_of_fintype]
  refine ⟨![y.1, y.2.1, y.2.2], ?_⟩
  funext i
  fin_cases i <;> simp [vq, Fin.sum_univ_three, Pi.basisFun_apply]

/-- **Lattice points of a half-open fundamental parallelepiped.**  If `det (f, g, k) = D > 0`,
the integer points whose Cramer numerators `det (y, g, k)`, `det (f, y, k)`, `det (f, g, y)` all
lie in `[0, D)` number at most `D` (they are distinct modulo the lattice of `f, g, k`, whose index
is `D`: `AddSubgroup.relIndex_eq_abs_det`). -/
theorem fund_card_le (f g k : ℤ × ℤ × ℤ) (hD : 0 < det3 f g k) (X : Finset (ℤ × ℤ × ℤ))
    (hX : ∀ y ∈ X, 0 ≤ det3 y g k ∧ det3 y g k < det3 f g k ∧ 0 ≤ det3 f y k ∧
      det3 f y k < det3 f g k ∧ 0 ≤ det3 f g y ∧ det3 f g y < det3 f g k) :
    (X.card : ℤ) ≤ det3 f g k := by
  classical
  set w : Fin 3 → (Fin 3 → ℚ) := ![vq f, vq g, vq k] with hw
  have hdet : (Matrix.of w).det = (det3 f g k : ℚ) := by
    rw [Matrix.det_fin_three]
    simp [hw, vq, det3]
    ring
  have hli : LinearIndependent ℚ w := by
    have := Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of w)
      (by rw [hdet]; exact_mod_cast hD.ne')
    exact this
  let b₁ := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let b₂ := Pi.basisFun ℚ (Fin 3)
  set L₂ := AddSubgroup.closure (Set.range b₂) with hL₂
  set L₁ := AddSubgroup.closure (Set.range b₁) with hL₁
  have hb₁ : ⇑b₁ = w := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hle : L₁ ≤ L₂ := by
    rw [hL₁, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [hb₁]
    fin_cases i <;> exact vq_mem _
  have hrel := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hle b₁ b₂ rfl rfl
  have hdet2 : b₂.det b₁ = (det3 f g k : ℚ) := by
    rw [Pi.basisFun_det_apply, hb₁, hdet]
  rw [hdet2] at hrel
  have hrelZ : (L₁.relIndex L₂ : ℤ) = det3 f g k := by
    have : ((L₁.relIndex L₂ : ℤ) : ℚ) = ((det3 f g k : ℤ) : ℚ) := by
      push_cast; rw [hrel, abs_of_pos (by exact_mod_cast hD)]
    exact_mod_cast this
  -- the injection into the quotient
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have hcardQ : (Nat.card Q : ℤ) = det3 f g k := by
    rw [← hrelZ]; rfl
  have hfin : Finite Q := Nat.finite_of_card_ne_zero (by
    intro h0; rw [h0] at hcardQ; push_cast at hcardQ; omega)
  let φ : X → Q := fun y => QuotientAddGroup.mk ⟨vq y.1, vq_mem _⟩
  have hinj : Function.Injective φ := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hφ
    have hφ' := QuotientAddGroup.eq.mp hφ
    rw [AddSubgroup.mem_addSubgroupOf] at hφ'
    have hmem : -vq y + vq y' ∈ L₁ := by simpa using hφ'
    rw [hL₁, AddSubgroup.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨n, hn⟩ := hmem
    rw [hb₁] at hn
    have c0 := congrFun hn 0
    have c1 := congrFun hn 1
    have c2 := congrFun hn 2
    simp [hw, vq, Fin.sum_univ_three] at c0 c1 c2
    have e0 : y'.1 = y.1 + (n 0 * f.1 + n 1 * g.1 + n 2 * k.1) := by
      have : ((y'.1 : ℤ) : ℚ) = ((y.1 + (n 0 * f.1 + n 1 * g.1 + n 2 * k.1) : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have e1 : y'.2.1 = y.2.1 + (n 0 * f.2.1 + n 1 * g.2.1 + n 2 * k.2.1) := by
      have : ((y'.2.1 : ℤ) : ℚ) = ((y.2.1 + (n 0 * f.2.1 + n 1 * g.2.1 + n 2 * k.2.1) : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have e2 : y'.2.2 = y.2.2 + (n 0 * f.2.2 + n 1 * g.2.2 + n 2 * k.2.2) := by
      have : ((y'.2.2 : ℤ) : ℚ) = ((y.2.2 + (n 0 * f.2.2 + n 1 * g.2.2 + n 2 * k.2.2) : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have d0 : det3 y' g k = det3 y g k + n 0 * det3 f g k := by
      simp only [det3]; rw [e0, e1, e2]; ring
    have d1 : det3 f y' k = det3 f y k + n 1 * det3 f g k := by
      simp only [det3]; rw [e0, e1, e2]; ring
    have d2 : det3 f g y' = det3 f g y + n 2 * det3 f g k := by
      simp only [det3]; rw [e0, e1, e2]; ring
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hX y hy
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hX y' hy'
    have z : ∀ m : ℤ, ∀ u v : ℤ, 0 ≤ u → u < det3 f g k → 0 ≤ v → v < det3 f g k →
        v = u + m * det3 f g k → m = 0 := by
      intro m u v hu hu' hv hv' huv
      rcases lt_trichotomy m 0 with hm | hm | hm
      · have : m * det3 f g k ≤ -det3 f g k := by nlinarith
        omega
      · exact hm
      · have : det3 f g k ≤ m * det3 f g k := by nlinarith
        omega
    have n0 := z _ _ _ a0 a1 b0 b1 d0
    have n1 := z _ _ _ a2 a3 b2 b3 d1
    have n2 := z _ _ _ a4 a5 b4 b5 d2
    rw [n0, n1, n2] at e0 e1 e2
    simp only [zero_mul, add_zero] at e0 e1 e2
    have : y = y' := by
      obtain ⟨y1, y2, y3⟩ := y
      obtain ⟨y1', y2', y3'⟩ := y'
      simp only at e0 e1 e2
      rw [e0, e1, e2]
    subst this
    rfl
  have := Nat.card_le_card_of_injective φ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  have h2 : ((X.card : ℕ) : ℤ) ≤ (Nat.card Q : ℤ) := by exact_mod_cast this
  rw [hcardQ] at h2
  exact h2

theorem bodyPoints_finite (H : ℕ) (t η : ℝ) : (bodyPoints H t η).Finite := by
  apply ((Set.finite_Icc (-(H : ℤ)) H).prod ((Set.finite_Icc (-(H : ℤ)) H).prod
    (Set.finite_Icc (-(H : ℤ)) H))).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, -⟩
  rw [abs_le] at ha hb hc
  exact ⟨ha, hb, hc⟩

theorem abs_cast_le {H : ℕ} {z : ℤ} (h : |z| ≤ (H : ℤ)) : |(z : ℝ)| ≤ (H : ℝ) := by
  rw [← Int.cast_abs]; exact_mod_cast h

theorem minor_le {H : ℕ} {u v u' v' : ℤ} (hu : |u| ≤ (H : ℤ)) (hv : |v| ≤ (H : ℤ))
    (hu' : |u'| ≤ (H : ℤ)) (hv' : |v'| ≤ (H : ℤ)) :
    |(u : ℝ) * v' - v * u'| ≤ 2 * (H : ℝ) ^ 2 := by
  have h1 := abs_cast_le hu
  have h2 := abs_cast_le hv
  have h3 := abs_cast_le hu'
  have h4 := abs_cast_le hv'
  have p1 : |(u : ℝ) * v'| ≤ (H : ℝ) * H := by
    rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) (Nat.cast_nonneg _)
  have p2 : |(v : ℝ) * u'| ≤ (H : ℝ) * H := by
    rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (Nat.cast_nonneg _)
  have := abs_sub ((u : ℝ) * v') ((v : ℝ) * u')
  nlinarith

theorem term_le {e m η B : ℝ} (he : |e| ≤ η) (hm : |m| ≤ B) : |e * m| ≤ η * B := by
  rw [abs_mul]; exact mul_le_mul he hm (abs_nonneg _) (le_trans (abs_nonneg _) he)

theorem det3_body_le {H : ℕ} {t η : ℝ} {f g k : ℤ × ℤ × ℤ} (hf : f ∈ bodyPoints H t η)
    (hg : g ∈ bodyPoints H t η) (hk : k ∈ bodyPoints H t η) :
    |(det3 f g k : ℝ)| ≤ 6 * (H : ℝ) ^ 2 * η := by
  obtain ⟨fa, fb, -, fe⟩ := hf
  obtain ⟨ga, gb, -, ge⟩ := hg
  obtain ⟨ka, kb, -, ke⟩ := hk
  have e : (det3 f g k : ℝ) =
      ((f.1 : ℝ) * t ^ 2 + f.2.1 * t + f.2.2) * ((g.1 : ℝ) * k.2.1 - g.2.1 * k.1) -
      ((g.1 : ℝ) * t ^ 2 + g.2.1 * t + g.2.2) * ((f.1 : ℝ) * k.2.1 - f.2.1 * k.1) +
      ((k.1 : ℝ) * t ^ 2 + k.2.1 * t + k.2.2) * ((f.1 : ℝ) * g.2.1 - f.2.1 * g.1) := by
    simp only [det3]; push_cast; ring
  rw [e]
  have A := term_le fe (minor_le ga gb ka kb)
  have B := term_le ge (minor_le fa fb ka kb)
  have C := term_le ke (minor_le fa fb ga gb)
  set X := ((f.1 : ℝ) * t ^ 2 + f.2.1 * t + f.2.2) * ((g.1 : ℝ) * k.2.1 - g.2.1 * k.1)
  set Y := ((g.1 : ℝ) * t ^ 2 + g.2.1 * t + g.2.2) * ((f.1 : ℝ) * k.2.1 - f.2.1 * k.1)
  set Z := ((k.1 : ℝ) * t ^ 2 + k.2.1 * t + k.2.2) * ((f.1 : ℝ) * g.2.1 - f.2.1 * g.1)
  have h1 := abs_sub X Y
  have h2 := abs_add_le (X - Y) Z
  linarith

theorem ediv_mem {N D : ℤ} (hD : 0 < D) (h1 : -D ≤ N) (h2 : N ≤ D) :
    -1 ≤ N / D ∧ N / D ≤ 1 := by
  have e := Int.emod_def N D
  have r0 := Int.emod_nonneg N hD.ne'
  have r1 := Int.emod_lt_of_pos N hD
  constructor
  · by_contra h
    push Not at h
    have : N / D ≤ -2 := by omega
    nlinarith
  · by_contra h
    push Not at h
    have : 2 ≤ N / D := by omega
    nlinarith

def shift (x f g k : ℤ × ℤ × ℤ) (m : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1 - m.1 * f.1 - m.2.1 * g.1 - m.2.2 * k.1, x.2.1 - m.1 * f.2.1 - m.2.1 * g.2.1 - m.2.2 * k.2.1,
    x.2.2 - m.1 * f.2.2 - m.2.1 * g.2.2 - m.2.2 * k.2.2)

/-- **Rank three.**  If the body contains three linearly independent integer points, it contains
at most `512 H² η` of them (the proof gives `162 H² η`).

Proof: take three body points `f, g, k` with `|det|` maximal, `D = |det| ≤ 6 H² η`
(`det3_body_le`).  Every body point `x` has Cramer coordinates in `[-1, 1]`, so `x` is one of 27
integer translates `m₁ f + m₂ g + m₃ k` of a point of the half-open fundamental parallelepiped,
which holds at most `D` integer points (`fund_card_le`). -/
@[blueprint (title := "Rank three: a full-rank body {|a|,|b|,|c| <= H, |f(t)| <= eta} has at most 512 H^2 eta integer points")]
theorem rank3_card_le (H : ℕ) (t η : ℝ) (hη : 0 < η) (S : Finset (ℤ × ℤ × ℤ))
    (hS : ∀ f ∈ S, f ∈ bodyPoints H t η)
    (hind : ∃ f ∈ bodyPoints H t η, ∃ g ∈ bodyPoints H t η, ∃ k ∈ bodyPoints H t η,
      det3 f g k ≠ 0) :
    (S.card : ℝ) ≤ 512 * (H : ℝ) ^ 2 * η := by
  classical
  have hfin := bodyPoints_finite H t η
  set T := hfin.toFinset with hT
  have hTm : ∀ x, x ∈ T ↔ x ∈ bodyPoints H t η := fun x => Set.Finite.mem_toFinset hfin
  obtain ⟨f₀, hf₀, g₀, hg₀, k₀, hk₀, hne⟩ := hind
  obtain ⟨⟨f, g, k⟩, hmem, hmax⟩ := (T ×ˢ T ×ˢ T).exists_max_image
    (fun p => |det3 p.1 p.2.1 p.2.2|) ⟨(f₀, g₀, k₀), by
      simp only [Finset.mem_product, hTm]; exact ⟨hf₀, hg₀, hk₀⟩⟩
  simp only [Finset.mem_product, hTm] at hmem
  obtain ⟨hf, hg, hk⟩ := hmem
  have hmax' : ∀ a ∈ bodyPoints H t η, ∀ b ∈ bodyPoints H t η, ∀ c ∈ bodyPoints H t η,
      |det3 a b c| ≤ |det3 f g k| := by
    intro a ha b hb c hc
    exact hmax (a, b, c) (by simp only [Finset.mem_product, hTm]; exact ⟨ha, hb, hc⟩)
  have hpos : 0 < |det3 f g k| :=
    lt_of_lt_of_le (abs_pos.mpr hne) (hmax' f₀ hf₀ g₀ hg₀ k₀ hk₀)
  -- orient: a triple with positive determinant equal to the maximum
  obtain ⟨g', hg', k', hk', hD, hD'⟩ : ∃ g' ∈ bodyPoints H t η, ∃ k' ∈ bodyPoints H t η,
      0 < det3 f g' k' ∧ det3 f g' k' = |det3 f g k| := by
    rcases lt_or_ge 0 (det3 f g k) with h | h
    · exact ⟨g, hg, k, hk, h, (abs_of_pos h).symm⟩
    · have e : det3 f k g = -det3 f g k := by simp only [det3]; ring
      refine ⟨k, hk, g, hg, ?_, ?_⟩
      · rw [e]; have := abs_pos.mp hpos; omega
      · rw [e, abs_of_nonpos h]
  set D := det3 f g' k' with hDdef
  have hb : ∀ a ∈ bodyPoints H t η, ∀ b ∈ bodyPoints H t η, ∀ c ∈ bodyPoints H t η,
      -D ≤ det3 a b c ∧ det3 a b c ≤ D := by
    intro a ha b hb c hc
    have := hmax' a ha b hb c hc
    rw [← hD'] at this
    exact abs_le.mp this
  -- coordinates
  let m : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x =>
    (det3 x g' k' / D, det3 f x k' / D, det3 f g' x / D)
  let r : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x => shift x f g' k' (m x)
  have hr0 : ∀ x, det3 (r x) g' k' = det3 x g' k' % D := by
    intro x
    have e : det3 (r x) g' k' = det3 x g' k' - (m x).1 * D := by
      simp only [r, shift, det3, hDdef]; ring
    rw [e, Int.emod_def]; simp only [m]; ring
  have hr1 : ∀ x, det3 f (r x) k' = det3 f x k' % D := by
    intro x
    have e : det3 f (r x) k' = det3 f x k' - (m x).2.1 * D := by
      simp only [r, shift, det3, hDdef]; ring
    rw [e, Int.emod_def]; simp only [m]; ring
  have hr2 : ∀ x, det3 f g' (r x) = det3 f g' x % D := by
    intro x
    have e : det3 f g' (r x) = det3 f g' x - (m x).2.2 * D := by
      simp only [r, shift, det3, hDdef]; ring
    rw [e, Int.emod_def]; simp only [m]; ring
  set R := S.image r with hR
  have hRcard : (R.card : ℤ) ≤ D := by
    apply fund_card_le f g' k' hD R
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    rw [hr0, hr1, hr2]
    exact ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD, Int.emod_nonneg _ hD.ne',
      Int.emod_lt_of_pos _ hD, Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
  set M := (Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)
  have hinj : Set.InjOn (fun x => (m x, r x)) S := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hm, hr⟩ := hxy
    have ex : x = shift (r x) f g' k' (-(m x).1, -(m x).2.1, -(m x).2.2) := by
      obtain ⟨x1, x2, x3⟩ := x
      simp only [r, shift, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    have ey : y = shift (r y) f g' k' (-(m y).1, -(m y).2.1, -(m y).2.2) := by
      obtain ⟨y1, y2, y3⟩ := y
      simp only [r, shift, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [ex, ey, hm, hr]
  have hmaps : ∀ x ∈ S, (m x, r x) ∈ M ×ˢ R := by
    intro x hx
    have hxb := hS x hx
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_image_of_mem r hx⟩
    obtain ⟨a1, a2⟩ := hb x hxb g' hg' k' hk'
    obtain ⟨b1, b2⟩ := hb f hf x hxb k' hk'
    obtain ⟨c1, c2⟩ := hb f hf g' hg' x hxb
    have u := ediv_mem hD a1 a2
    have v := ediv_mem hD b1 b2
    have w := ediv_mem hD c1 c2
    simp only [M, m, Finset.mem_product, Finset.mem_Icc]
    exact ⟨u, v, w⟩
  have hcard : S.card ≤ (M ×ˢ R).card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hMcard : M.card = 27 := by simp [M]
  rw [Finset.card_product, hMcard] at hcard
  have hDle : (D : ℝ) ≤ 6 * (H : ℝ) ^ 2 * η := by
    have := det3_body_le hf hg' hk'
    rw [abs_of_pos (by exact_mod_cast hD)] at this
    exact this
  have h1 : (S.card : ℝ) ≤ 27 * (R.card : ℝ) := by exact_mod_cast hcard
  have h2 : (R.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hRcard
  have hH : 0 ≤ (H : ℝ) ^ 2 * η := by positivity
  nlinarith

end NormalNumbers.BorelClass.LatticeMark
