/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzQuadraticPrefixes

/-!
# The Newton shadow of a quadratic `3x + 1` orbit

For an orbit with `o 0 ^ 2 = d` write `c = sc b n`, `t = ones b 0 n` and
`M = normCarry d 0 b n = (c² - d 9ᵗ) / 2^(n+1)`.  Squaring `2ⁿ oₙ - c = 3ᵗ o₀` gives the exact
identity (`newton_identity`)

`c · oₙ = M + 2^(n-1) · oₙ²`.

The quadratic term is 2-adically negligible, so `oₙ ≡ M / c (mod 2^(n-1))`: for its next `n - 1`
steps the quadratic orbit has the parities of the *rational* point `M / c` (`quadratic_shadow`).
This is one Newton step for `X² - d` read at time `n`.

**Coupling of two switches.**  The one-centred carry is `M + c + 2^(n-1)`
(`normCarry_center_difference`).  A one-run of length `L ≤ n - 1` at time `n` therefore divides
`M + c`, not only `M + c + 2^(n-1)` (`one_run_dvd`).  Across a zero-run `[q, n)` the numerator
`c` and the odd count `t` do not move, so `|M + c|` is controlled by data at the *start* `q` of the
zero-run (`coupled_switch`): the one-run that follows a zero-run is bounded by where that zero-run
began, however long it lasted.  The size bound on the full one-centred carry alone gives only
`L ≤ n - 1`.

Consequences: no quadratic point has the doubling itinerary `geometric`, for any radicand
(`not_quadratic_geometric`; `CollatzOriginalNorm.not_sqrt_seventeen_geometric` was the case
`d = 17`, by a finite check), and for a negative radicand a zero-run `[q, n)` with `n ≥ 2q` is
followed by fewer than `2q - 1` ones once `q ≥ 3(|d| + 2)` (`short_one_run_after_zero_run`).

**What this does not give.**  The bound is one inequality per switch.  Itineraries whose runs grow
geometrically with a ratio below about `1.72` satisfy it, so it improves the base of the
logarithmic transition floor and no more.  It is silent on a zero-run that follows a one-run, where
`c / 2ⁿ` is large.  `CollatzTransitionFloor.InjectiveTransitionPolynomialBound` is untouched.

Probe: `experiments/conjugate_drift/newton_shadow.py` (exact; ten quadratic orbits to 3000 steps;
the doubling control violates the coupled bound, a wrong radicand breaks the shadow).
-/

namespace NormalNumbers.ConjugateDrift.CollatzNewtonShadow

open Function Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzOriginalNorm
open NormalNumbers.ConjugateDrift.CollatzTransitionTruncation
open NormalNumbers.ConjugateDrift.CollatzQuadraticPrefixes

/-! ### The identity and the rational shadow -/

/-- **Newton identity.**  `sc · oₙ = normCarry + 2^(n-1) · oₙ²` on a quadratic orbit. -/
@[blueprint (title := "Newton identity: sc * o_n = normCarry + 2^(n-1) * o_n^2 on a quadratic 3x+1 orbit")]
theorem newton_identity (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    (sc b (k + 2) : ℤ_[2]) * o (k + 2) =
      (normCarry d 0 b (k + 2) : ℤ_[2]) + 2 ^ (k + 1) * o (k + 2) ^ 2 := by
  have hs := sc_affine o b horb (k + 2)
  rw [normCarry_cast d 0 o b horb hroot k]
  simp only [Int.cast_zero, add_zero]
  linear_combination (-(o (k + 2))) * hs

/-- The congruence form: `sc · oₙ ≡ normCarry (mod 2^(n-1))`. -/
theorem shadow_dvd (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    (2 : ℤ_[2]) ^ (k + 1) ∣
      (sc b (k + 2) : ℤ_[2]) * o (k + 2) - (normCarry d 0 b (k + 2) : ℤ_[2]) :=
  ⟨o (k + 2) ^ 2, by rw [newton_identity d o b horb hroot k]; ring⟩

/-- A square root of an odd integer starts with an odd step. -/
theorem first_bit_of_odd (d : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) : b 0 = true := by
  by_contra hb
  have hb' : b 0 = false := by simpa using hb
  have hs := horb 0
  simp only [hb', Bool.false_eq_true, if_false] at hs
  have hlt : ‖o 0‖ < 1 := by
    rw [← hs, PadicInt.norm_lt_one_iff_dvd]
    exact ⟨o (0 + 1), rfl⟩
  rw [root_norm_one d hd _ hroot] at hlt
  exact lt_irrefl _ hlt

/-- After an initial odd step the numerator `sc` is odd. -/
theorem sc_odd (b : ℕ → Bool) (hb : b 0 = true) (n : ℕ) (hn : 1 ≤ n) : Odd (sc b n) := by
  induction n, hn using Nat.le_induction with
  | base => simp [sc, hb]
  | succ n hn ih =>
    cases hbn : b n
    · simpa [sc, hbn] using ih
    · have h2 : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      have h3 : Odd (3 * sc b n) := Nat.odd_mul.mpr ⟨by decide, ih⟩
      have he : sc b (n + 1) = 3 * sc b n + 2 ^ n := by simp [sc, hbn]
      rw [he]
      exact h3.add_even h2

/-- **Rational shadow.**  From time `n = k + 2` the quadratic orbit has, for `n - 1` steps, the
parities of any `3x + 1` orbit started at the rational point `normCarry / sc`. -/
@[blueprint (title := "A quadratic 3x+1 orbit shadows the rational point normCarry/sc for n-1 steps after time n")]
theorem quadratic_shadow (d : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ)
    (c : ℕ → ℤ_[2]) (a : ℕ → Bool) (hc : IsOrbit (3 : ℤ_[2]) 1 c a)
    (h0 : (sc b (k + 2) : ℤ_[2]) * c 0 = (normCarry d 0 b (k + 2) : ℤ_[2])) :
    ∀ j, j < k + 1 → b (k + 2 + j) = a j := by
  have hb0 := first_bit_of_odd d hd o b horb hroot
  have hodd : Odd ((sc b (k + 2) : ℕ) : ℤ) := by
    exact_mod_cast sc_odd b hb0 (k + 2) (by omega)
  have hnorm : ‖((sc b (k + 2) : ℕ) : ℤ_[2])‖ = 1 := by
    have h := norm_int_eq_one_of_odd hodd
    simpa using h
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.mpr hnorm).exists_right_inv
  have hN := newton_identity d o b horb hroot k
  have hz : o (k + 2) = c 0 + 2 ^ (k + 1) * (u * o (k + 2) ^ 2) := by
    linear_combination u * hN - u * h0 - (o (k + 2) - c 0) * hu
  exact orbit_prefix_congr (k + 1) 3 (fun j => o (k + 2 + j)) c (fun j => b (k + 2 + j)) a
    (u * o (k + 2) ^ 2) (fun j => horb (k + 2 + j)) (fun n _ => hc n) hz

/-! ### Runs and the two carries -/

/-- A one-run of length `L` at time `n` puts `oₙ + 1` in `2^L ℤ₂`. -/
theorem one_run_padic_dvd (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (n L : ℕ) (hrun : ∀ j < L, b (n + j) = true) : (2 : ℤ_[2]) ^ L ∣ o n + 1 := by
  have h1 := congrArg norm (orbit_one_run o b horb n L hrun)
  rw [norm_mul, norm_mul, CollatzSubspace.norm_two_pow', norm_three_pow, one_mul] at h1
  apply Ideal.mem_span_singleton.mp
  apply (PadicInt.norm_le_pow_iff_mem_span_pow (o n + 1) L).mp
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← h1]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

/-- The one-centred carry is divisible by `2^L` on a one-run of any length `L`. -/
theorem one_run_dvd_one (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k L : ℕ)
    (hrun : ∀ j < L, b (k + 2 + j) = true) : (2 : ℤ) ^ L ∣ normCarry d 1 b (k + 2) := by
  apply int_dvd_of_padic
  rw [normCarry_cast d 1 o b horb hroot k]
  simp only [Int.cast_one]
  exact Dvd.dvd.mul_right (one_run_padic_dvd o b horb (k + 2) L hrun) _

/-- **The switch term is invisible to a short one-run.**  A one-run of length `L ≤ n - 1` at
time `n = k + 2` divides `normCarry d 0 + sc`, the one-centred carry without its `2^(n-1)`. -/
@[blueprint (title := "A one-run of length at most n-1 at time n divides normCarry + sc")]
theorem one_run_dvd (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k L : ℕ) (hL : L ≤ k + 1)
    (hrun : ∀ j < L, b (k + 2 + j) = true) :
    (2 : ℤ) ^ L ∣ normCarry d 0 b (k + 2) + sc b (k + 2) := by
  have h1 := one_run_dvd_one d o b horb hroot k L hrun
  have hc := normCarry_center_difference d o b horb hroot k
  have h2 : (2 : ℤ) ^ L ∣ 2 ^ (k + 1) := pow_dvd_pow 2 hL
  have he : normCarry d 0 b (k + 2) + sc b (k + 2) =
      normCarry d 1 b (k + 2) - 2 ^ (k + 1) := by linarith
  rw [he]
  exact dvd_sub h1 h2

/-- A one-run of length at least `n` at time `n = k + 2` forces `2^(n-1) ∣ normCarry d 0 + sc`
and makes that sum nonzero. -/
theorem long_one_run_dvd (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ)
    (hrun : ∀ j < k + 2, b (k + 2 + j) = true) :
    (2 : ℤ) ^ (k + 1) ∣ normCarry d 0 b (k + 2) + sc b (k + 2) ∧
      normCarry d 0 b (k + 2) + sc b (k + 2) ≠ 0 := by
  have h1 := one_run_dvd_one d o b horb hroot k (k + 2) hrun
  have hc := normCarry_center_difference d o b horb hroot k
  have he : normCarry d 0 b (k + 2) + sc b (k + 2) =
      normCarry d 1 b (k + 2) - 2 ^ (k + 1) := by linarith
  have hp : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [he]
    exact dvd_sub ((pow_dvd_pow 2 (by omega : k + 1 ≤ k + 2)).trans h1) dvd_rfl
  · rw [he]
    intro h0
    have h3 : normCarry d 1 b (k + 2) = 2 ^ (k + 1) := by linarith
    rw [h3] at h1
    have h4 := Int.le_of_dvd hp h1
    have h5 : (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    linarith

/-! ### Sizes at the start of a zero-run -/

/-- `sc b n + 2ⁿ ≤ 3ⁿ`. -/
theorem sc_add_pow_le (b : ℕ → Bool) : ∀ n, sc b n + 2 ^ n ≤ 3 ^ n
  | 0 => by simp [sc]
  | n + 1 => by
    have ih := sc_add_pow_le b n
    cases hb : b n
    · simp only [sc, hb, Bool.false_eq_true, if_false]
      rw [pow_succ, pow_succ]
      omega
    · simp only [sc, hb, if_true]
      rw [pow_succ, pow_succ]
      omega

/-- The numerator does not move along even steps. -/
theorem sc_eq_of_no_odd (b : ℕ → Bool) {q n : ℕ} (h : q ≤ n)
    (hno : ∀ i, q ≤ i → i < n → b i = false) : sc b n = sc b q := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hb := hno n hn (by omega)
    have h1 := ih (fun i h1 h2 => hno i h1 (by omega))
    have he : sc b (n + 1) = sc b n := by simp [sc, hb]
    rw [he, h1]

/-- After a zero-run `[q, n)` the size of `normCarry d 0 + sc` at time `n` is bounded by the
numerator and the odd count at time `q`. -/
theorem newton_sum_size (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (q k : ℕ) (hq : q ≤ k + 2)
    (hz : ∀ i, q ≤ i → i < k + 2 → b i = false) :
    |normCarry d 0 b (k + 2) + sc b (k + 2)| * 2 ^ (k + 3) ≤
      (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * 2 ^ (k + 3) := by
  have hsc : sc b (k + 2) = sc b q := sc_eq_of_no_odd b hq hz
  have hon : ones b 0 (k + 2) = ones b 0 q := ones_eq_of_no_odd b hq hz
  have hM := Int.mul_ediv_cancel' (normNumer_dvd d 0 o b horb hroot k)
  change 2 ^ (k + 3) * normCarry d 0 b (k + 2) = normNumer d 0 b (k + 2) at hM
  have hnum : normNumer d 0 b (k + 2) = (sc b q : ℤ) ^ 2 - d * 9 ^ ones b 0 q := by
    simp only [normNumer, zero_mul, add_zero, hsc, hon]
    rw [pow_mul]
    norm_num
  have hp : (0 : ℤ) < 2 ^ (k + 3) := by positivity
  have h9 : (0 : ℤ) ≤ 9 ^ ones b 0 q := by positivity
  have hsq : (0 : ℤ) ≤ (sc b q : ℤ) ^ 2 := by positivity
  have habsM : |normCarry d 0 b (k + 2)| * 2 ^ (k + 3) ≤
      (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q := by
    have he : |normCarry d 0 b (k + 2)| * 2 ^ (k + 3) = |normNumer d 0 b (k + 2)| := by
      rw [← hM, abs_mul, abs_of_pos hp]
      ring
    rw [he, hnum]
    calc |(sc b q : ℤ) ^ 2 - d * 9 ^ ones b 0 q|
        = |(sc b q : ℤ) ^ 2 + -(d * 9 ^ ones b 0 q)| := by rw [sub_eq_add_neg]
      _ ≤ |(sc b q : ℤ) ^ 2| + |-(d * 9 ^ ones b 0 q)| := abs_add_le _ _
      _ = (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q := by
          rw [abs_neg, abs_of_nonneg hsq, abs_mul, abs_of_nonneg h9]
  have htri : |normCarry d 0 b (k + 2) + sc b (k + 2)| ≤
      |normCarry d 0 b (k + 2)| + sc b q := by
    rw [hsc]
    calc |normCarry d 0 b (k + 2) + (sc b q : ℤ)|
        ≤ |normCarry d 0 b (k + 2)| + |(sc b q : ℤ)| := abs_add_le _ _
      _ = |normCarry d 0 b (k + 2)| + sc b q := by
          rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (sc b q : ℤ))]
  calc |normCarry d 0 b (k + 2) + sc b (k + 2)| * 2 ^ (k + 3)
      ≤ (|normCarry d 0 b (k + 2)| + sc b q) * 2 ^ (k + 3) :=
        mul_le_mul_of_nonneg_right htri hp.le
    _ = |normCarry d 0 b (k + 2)| * 2 ^ (k + 3) + sc b q * 2 ^ (k + 3) := by ring
    _ ≤ (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * 2 ^ (k + 3) := by linarith

/-! ### The coupled switch bound -/

/-- **Coupled switch bound.**  If a zero-run `[q, n)` is followed by a one-run of length
`L ≤ n - 1`, and `normCarry d 0 + sc` does not vanish at time `n`, then
`2^L · 2^(n+1) ≤ sc(q)² + |d| 9^(ones q) + sc(q) · 2^(n+1)`: the run after the switch at `n` is
bounded by data at the previous switch `q`. -/
@[blueprint (title := "Coupled switch bound: the one-run after a zero-run [q,n) is bounded by data at q")]
theorem coupled_switch (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (q n L : ℕ) (hq : q ≤ n)
    (hn : 2 ≤ n) (hz : ∀ i, q ≤ i → i < n → b i = false)
    (hrun : ∀ i, n ≤ i → i < n + L → b i = true) (hL : L + 1 ≤ n)
    (hne : normCarry d 0 b n + sc b n ≠ 0) :
    (2 : ℤ) ^ L * 2 ^ (n + 1) ≤
      (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * 2 ^ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hdvd := one_run_dvd d o b horb hroot k L (by omega)
    (fun j hj => hrun (k + 2 + j) (by omega) (by omega))
  have hle : (2 : ℤ) ^ L ≤ |normCarry d 0 b (k + 2) + sc b (k + 2)| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  have hsize := newton_sum_size d o b horb hroot q k hq hz
  have hp : (0 : ℤ) < 2 ^ (k + 3) := by positivity
  calc (2 : ℤ) ^ L * 2 ^ (k + 2 + 1)
      ≤ |normCarry d 0 b (k + 2) + sc b (k + 2)| * 2 ^ (k + 3) :=
        mul_le_mul_of_nonneg_right hle hp.le
    _ ≤ _ := hsize

/-- The same bound for a one-run of length at least `n`; no nonvanishing hypothesis is needed. -/
theorem coupled_switch_long (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (q n : ℕ) (hq : q ≤ n)
    (hn : 2 ≤ n) (hz : ∀ i, q ≤ i → i < n → b i = false)
    (hrun : ∀ i, n ≤ i → i < n + n → b i = true) :
    (4 : ℤ) ^ n ≤ (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * 2 ^ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hdvd, hne⟩ := long_one_run_dvd d o b horb hroot k
    (fun j hj => hrun (k + 2 + j) (by omega) (by omega))
  have hle : (2 : ℤ) ^ (k + 1) ≤ |normCarry d 0 b (k + 2) + sc b (k + 2)| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  have hsize := newton_sum_size d o b horb hroot q k hq hz
  have hp : (0 : ℤ) < 2 ^ (k + 3) := by positivity
  have h4 : (4 : ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 ^ (k + 3) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  calc (4 : ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 ^ (k + 3) := h4
    _ ≤ |normCarry d 0 b (k + 2) + sc b (k + 2)| * 2 ^ (k + 3) :=
        mul_le_mul_of_nonneg_right hle hp.le
    _ ≤ _ := hsize

/-- Crude size bounds at the start of the zero-run: `sc(q)² + |d| 9^(ones q) ≤ 9^q (1 + |d|)`
and `sc(q) ≤ 3^q`. -/
theorem start_size_le (d : ℤ) (b : ℕ → Bool) (q : ℕ) (T : ℤ) (hT : 0 ≤ T) :
    (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * T ≤ 9 ^ q * (1 + |d|) + 3 ^ q * T := by
  have hsc : (sc b q : ℤ) ≤ 3 ^ q := by
    have h' : sc b q ≤ 3 ^ q := (Nat.le_add_right _ _).trans (sc_add_pow_le b q)
    exact_mod_cast h'
  have hsc0 : (0 : ℤ) ≤ (sc b q : ℤ) := by positivity
  have h1 : (sc b q : ℤ) ^ 2 ≤ 9 ^ q := by
    have h := pow_le_pow_left₀ hsc0 hsc 2
    have e : ((3 : ℤ) ^ q) ^ 2 = 9 ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rwa [e] at h
  have h2 : (9 : ℤ) ^ ones b 0 q ≤ 9 ^ q :=
    pow_le_pow_right₀ (by norm_num) (ones_le_self b q)
  have h3 : |d| * 9 ^ ones b 0 q ≤ |d| * 9 ^ q := mul_le_mul_of_nonneg_left h2 (abs_nonneg d)
  have h4 : (sc b q : ℤ) * T ≤ 3 ^ q * T := mul_le_mul_of_nonneg_right hsc hT
  calc (sc b q : ℤ) ^ 2 + |d| * 9 ^ ones b 0 q + sc b q * T
      ≤ 9 ^ q + |d| * 9 ^ q + 3 ^ q * T := by linarith
    _ = 9 ^ q * (1 + |d|) + 3 ^ q * T := by ring

/-- `(q + 3) 3^q ≤ 3 · 4^q`. -/
theorem four_pow_growth : ∀ q : ℕ, ((q : ℤ) + 3) * 3 ^ q ≤ 3 * 4 ^ q
  | 0 => by norm_num
  | q + 1 => by
    have ih := four_pow_growth q
    have h3 : (0 : ℤ) ≤ (q : ℤ) * 3 ^ q := by positivity
    rw [pow_succ, pow_succ]
    push_cast
    nlinarith

/-- For `q ≥ 3(|d| + 2)`: `(3 + |d|) 3^q ≤ 4^q`. -/
theorem growth_of_large (d : ℤ) (q : ℕ) (hq : 3 * (d.natAbs + 2) ≤ q) :
    (3 + |d|) * 3 ^ q ≤ (4 : ℤ) ^ q := by
  have h := four_pow_growth q
  have hd : (|d| : ℤ) = (d.natAbs : ℤ) := (Int.natCast_natAbs d).symm
  have hq' : (3 : ℤ) * ((d.natAbs : ℤ) + 2) ≤ (q : ℤ) := by exact_mod_cast hq
  have h3 : (0 : ℤ) < 3 ^ q := by positivity
  rw [hd]
  nlinarith

/-- The arithmetic core: `Y² ≤ X² K + 2XY` is impossible when `(2 + K) X ≤ Y`, `0 < X`,
`1 ≤ K`. -/
theorem no_room (X Y K : ℤ) (hX : 0 < X) (hK : 1 ≤ K) (hg : (2 + K) * X ≤ Y)
    (h : Y * Y ≤ X * X * K + X * (2 * Y)) : False := by
  have hXY : X < Y := by nlinarith
  have hY : 0 < Y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hg hY.le, mul_pos (mul_pos (by linarith : (0 : ℤ) < K) hX)
    (sub_pos.mpr hXY)]

/-- **No doubling switch.**  For `q ≥ 3(|d| + 2)` a quadratic orbit never has a zero-run
`[q, 2q)` followed by a one-run `[2q, 4q)`. -/
@[blueprint (title := "No quadratic 3x+1 orbit has a zero-run [q,2q) followed by a one-run [2q,4q) for large q")]
theorem no_doubling_switch (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (q : ℕ)
    (hq : 3 * (d.natAbs + 2) ≤ q)
    (hz : ∀ i, q ≤ i → i < 2 * q → b i = false)
    (hrun : ∀ i, 2 * q ≤ i → i < 4 * q → b i = true) : False := by
  have h := coupled_switch_long d o b horb hroot q (2 * q) (by omega) (by omega) hz
    (fun i h1 h2 => hrun i h1 (by omega))
  have hT : (0 : ℤ) ≤ 2 ^ (2 * q + 1) := by positivity
  have h' := h.trans (start_size_le d b q _ hT)
  have hg := growth_of_large d q hq
  have e1 : (4 : ℤ) ^ (2 * q) = 4 ^ q * 4 ^ q := by rw [two_mul, pow_add]
  have e2 : (9 : ℤ) ^ q = 3 ^ q * 3 ^ q := by rw [← mul_pow]; norm_num
  have e3 : (2 : ℤ) ^ (2 * q + 1) = 2 * 4 ^ q := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [e1, e2, e3] at h'
  exact no_room (3 ^ q) (4 ^ q) (1 + |d|) (by positivity) (by linarith [abs_nonneg d])
    (by linarith) (by linarith)

/-- **The doubling itinerary is not quadratic.**  No 2-adic integer whose square is an integer
has the itinerary `geometric` (constant on each dyadic block, alternating between blocks).  The
radicand is arbitrary and fixed; `CollatzQuadraticPrefixes.geometric_prefix_realized` realizes
every finite prefix with a radicand that grows with the prefix. -/
@[blueprint (title := "The doubling itinerary geometric is not the 3x+1 itinerary of any quadratic point")]
theorem not_quadratic_geometric (d : ℤ) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o CollatzTransitionBalanced.geometric) : o 0 ^ 2 ≠ d := by
  intro hroot
  set J := 3 * (d.natAbs + 2) with hJ
  have hlt : 2 * J + 1 < 2 ^ (2 * J + 1) := Nat.lt_two_pow_self
  refine no_doubling_switch d o _ horb hroot (2 ^ (2 * J + 1)) (by omega) ?_ ?_
  · intro i h1 h2
    have h2' : i < 2 ^ (2 * J + 1 + 1) := by rw [pow_succ]; omega
    rw [CollatzTransitionBalanced.geometric_block h1 h2']
    simp
  · intro i h1 h2
    have h1' : 2 ^ (2 * J + 1 + 1) ≤ i := by rw [pow_succ]; omega
    have h2' : i < 2 ^ (2 * J + 1 + 1 + 1) := by rw [pow_succ, pow_succ]; omega
    rw [CollatzTransitionBalanced.geometric_block h1' h2']
    have : (2 * J + 1 + 1) % 2 = 0 := by omega
    simp [this]

/-- **Newton strength, negative radicand.**  If `d < 0`, `q ≥ 3(|d| + 2)` and a zero-run
`[q, n)` reaches `n ≥ 2q`, then the one-run starting at `n` has fewer than `2q - 1` steps,
however large `n` is.  The size of the one-centred carry alone allows `n - 1`. -/
@[blueprint (title := "After a zero-run [q,n) with n >= 2q a negative-radicand orbit has fewer than 2q-1 ones")]
theorem short_one_run_after_zero_run (d : ℤ) (hd : d < 0) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (q n : ℕ)
    (hq : 3 * (d.natAbs + 2) ≤ q) (hn : 2 * q ≤ n)
    (hz : ∀ i, q ≤ i → i < n → b i = false)
    (hrun : ∀ i, n ≤ i → i < n + (2 * q - 1) → b i = true) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hne : normCarry d 0 b (k + 2) + sc b (k + 2) ≠ 0 := by
    have h1 := normCarry_pos_of_negative d hd o b horb hroot 0 k
    have h2 : (0 : ℤ) ≤ (sc b (k + 2) : ℤ) := by positivity
    linarith
  have h := coupled_switch d o b horb hroot q (k + 2) (2 * q - 1) (by omega) (by omega) hz hrun
    (by omega) hne
  have hT : (0 : ℤ) ≤ 2 ^ (k + 2 + 1) := by positivity
  have h' := h.trans (start_size_le d b q _ hT)
  have hg := growth_of_large d q hq
  have e2 : (9 : ℤ) ^ q = 3 ^ q * 3 ^ q := by rw [← mul_pow]; norm_num
  have e4 : (2 : ℤ) * 2 ^ (2 * q - 1) = 4 ^ q := by
    rw [← pow_succ', show 2 * q - 1 + 1 = 2 * q by omega, pow_mul]
    norm_num
  have hT2 : (2 : ℤ) * 4 ^ q ≤ 2 ^ (k + 2 + 1) := by
    have e : (2 : ℤ) * 4 ^ q = 2 ^ (2 * q + 1) := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [e]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hX : (0 : ℤ) < 3 ^ q := by positivity
  have hY : (0 : ℤ) < 4 ^ q := by positivity
  rw [e2] at h'
  -- with `P = 2^(2q-1)`, `Y = 2P`, `T ≥ 2Y`: `(Y - 2X) T ≤ 2 X² K`, hence `Y² ≤ X² K + 2XY`
  have hYX : (0 : ℤ) ≤ 4 ^ q - 2 * 3 ^ q := by nlinarith [abs_nonneg d]
  have hmain : (4 : ℤ) ^ q * 4 ^ q ≤ 3 ^ q * 3 ^ q * (1 + |d|) + 3 ^ q * (2 * 4 ^ q) := by
    have h5 : (4 ^ q - 2 * 3 ^ q : ℤ) * 2 ^ (k + 2 + 1) ≤ 2 * (3 ^ q * 3 ^ q * (1 + |d|)) := by
      have : (4 ^ q - 2 * 3 ^ q : ℤ) * 2 ^ (k + 2 + 1) =
          2 * (2 ^ (2 * q - 1) * 2 ^ (k + 2 + 1)) - 2 * (3 ^ q * 2 ^ (k + 2 + 1)) := by
        rw [← e4]
        ring
      rw [this]
      linarith
    have h6 : (4 ^ q - 2 * 3 ^ q : ℤ) * (2 * 4 ^ q) ≤ (4 ^ q - 2 * 3 ^ q) * 2 ^ (k + 2 + 1) :=
      mul_le_mul_of_nonneg_left hT2 hYX
    nlinarith
  exact no_room (3 ^ q) (4 ^ q) (1 + |d|) hX (by linarith [abs_nonneg d]) (by linarith) hmain

end NormalNumbers.ConjugateDrift.CollatzNewtonShadow
