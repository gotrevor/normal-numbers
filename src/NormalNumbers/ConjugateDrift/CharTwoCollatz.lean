/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzFamily

/-!
# The characteristic-2 sibling of the Collatz-Borel dichotomy

Replace `ℤ₂` by `𝔽₂⟦X⟧`, `ℤ` by `𝔽₂[X]` and the uniformizer `2` by `X`.  The accelerated map
becomes `f ↦ f / X` (constant term `0`) or `f ↦ (q f + d) / X` (constant term `1`), for `q`, `d`
with constant term `1`; the itinerary is again forced and the map is again conjugate to the full
shift.  The statement "the orbit of an algebraic point repeats or its itinerary is normal"
(`CollatzFamily.AlgebraicDichotomyAt`) transcribes to `CharTwoDichotomyAt q d`.

**The carry-free shadow.**  The digit dictionary `2 ↦ X` sends an odd `q = ∑ qᵢ 2ⁱ` to
`shadow q = ∑ qᵢ Xⁱ`: the `qx + 1` map with every carry dropped.  `shadow 3 = 1 + X`
(`shadow_three`) and `shadow 5 = (1 + X)²` (`shadow_five`).

| | characteristic 0 (`ℤ₂`) | characteristic 2 (`𝔽₂⟦X⟧`) |
|---|---|---|
| contracting member, rational points | `q = ±1`: every integer orbit repeats (`CollatzFamily.not_injective_of_unit`) | `deg q ≤ 1`: every rational orbit repeats (`not_injective_of_rational_seed`) |
| contracting member, irrational algebraic points | `q = ±1`: normal itinerary is `TwoAdicBorel` (open, believed) | `shadow 3 = 1 + X`: **false**.  The quadratic irrational `F = ∑ X^(2^i)` (`F² = F + X`) has itinerary `0 1 · 0 1 · 00 11 · 0⁴ 1⁴ · 0⁸ 1⁸ ⋯`, the second binary digit of the position (`not_charTwoDichotomyAt_shadow_three`) |
| `shadow 5 = (1 + X)²`, rational points | `q = 5`: open (positive drift) | **false**.  The polynomial `1 + X + X³` has a non-repeating orbit whose itinerary never contains `00` (`not_charTwoDichotomyAt_shadow_five`) |
| every square multiplier `q²` | no analogue | **false**.  `F²` has a non-repeating orbit whose itinerary avoids `11` (`not_charTwoDichotomyAt_sq_mul`) |

**Role: a known-false sibling** (compare `BorelClass/CharTwoSibling.lean`, which does this for the
binary shift).  Both halves of the dichotomy fail once `2 = 0`, and they fail at the shadows of
the multipliers the Collatz problem is about: the irrational half at the shadow of `3`, in the
contracting regime where the rational half is a theorem, and the rational half at the shadow of
`5`.  The map `1 + X` is not a finite-state recoding of the shift (the odd branch multiplies the
tail by `1 + X`, and `(1 + X)^t` takes infinitely many values), so this is the sibling of the
members `q ≠ ±1`, not of the units.  Hence a proof of `AlgebraicDichotomy 3`, of
`CollatzRational.IrrationalCollatzBorel`, or of the positive-drift clause for `5x + 1` cannot be
characteristic-free: an argument that uses only the ring structure, the conjugacy to the shift,
the affine form `o k = (q^t x + e) / π^k` of the orbit (`orb_affine`), heights and the product
formula runs verbatim over `𝔽₂[X]` and would prove a false statement.  It must consume a carry.

**The sibling does not fail uniformly** (`CharTwoShadowDichotomy`, numerics in
`experiments/conjugate_drift/char_two_shadows.py`).  The shadows of `11, 13, 25, 27, 29, 31` look
as the conjecture predicts on every seed tested, so the earlier open node "every algebraic series
is non-normal under every `q`" (`CharTwoAlgebraicNeverNormal`) is numerically refuted.  The
failures are tied to Frobenius, not to characteristic 2 as such.

**Mechanism of the counterexamples.**  Frobenius: `(a + b)^(2^m) = a^(2^m) + b^(2^m)`.  A run of
`t` odd steps multiplies the distance to the odd fixed point by `(q / X)^t`, and for `t` a power
of two that is a sparse series; the orbit returns to a rescaled copy of itself after `2^m` steps
(`orbF_A`, `orbF_B` for `F`; `orbP_I`, `orbP_II`, `orbP_III` for `1 + X + X³`).  For a square
multiplier the endomorphism `f ↦ f²` itself conjugates the `q`-orbit of `f` into the `q²`-orbit
of `f²` (`orb_sq`, `itin_sq_odd`).  Over `ℤ` the binomial `(1 + 2)^t` has no such collapse and
`ℤ₂` has no Frobenius.

**Prior work.**  Matthews and Leigh (J. Number Theory 25, 1987) study `3x + 1` analogues over
`𝔽_q[x]` and exhibit divergent trajectories with a regular pattern; the polynomial example here is
of that kind and was found by a search (`experiments/conjugate_drift/char_two_collatz.py`), not
transcribed.  The paper was recalled, not re-read: no claim that the two examples coincide, and no
claim about what is new.  The irrational examples have not been searched for in the literature.

**Weight.**  Explicit orbits, a degree bound and the Frobenius identity.  Nothing here says
anything about any orbit over `ℤ₂`.
-/

namespace NormalNumbers.ConjugateDrift.CharTwoCollatz

open Function PowerSeries
open NormalNumbers.ConjugateDrift.CollatzBorel

/-- `o` is an orbit of the accelerated `qx + d` map with uniformizer `π` and itinerary `b`.
`CollatzBorel.IsOrbit` is the case `π = 2`. -/
def IsOrbitAt {R : Type*} [CommRing R] (π q d : R) (o : ℕ → R) (b : ℕ → Bool) : Prop :=
  ∀ k, π * o (k + 1) = if b k then q * o k + d else o k

/-- Consistency with `CollatzBorel.IsOrbit`. -/
theorem isOrbitAt_two_iff {R : Type*} [CommRing R] (q d : R) (o : ℕ → R) (b : ℕ → Bool) :
    IsOrbitAt 2 q d o b ↔ IsOrbit q d o b := Iff.rfl

/-- **The sibling statement.**  `CollatzFamily.AlgebraicDichotomyAt` with `ℤ_[2]`, `ℤ`, `2`
replaced by `𝔽₂⟦X⟧`, `𝔽₂[X]`, `X`: the orbit of a power series algebraic over `𝔽₂[X]` repeats or
its itinerary is normal. -/
def CharTwoDichotomyAt (q d : Polynomial (ZMod 2)) : Prop :=
  ∀ (o : ℕ → PowerSeries (ZMod 2)) (b : ℕ → Bool),
    IsOrbitAt (X : PowerSeries (ZMod 2)) (q : PowerSeries (ZMod 2)) (d : PowerSeries (ZMod 2)) o b →
    IsAlgebraic (Polynomial (ZMod 2)) (o 0) →
    ¬ Injective o ∨ IsNormalSequence 2 (bits b)

/-! ## Generic lemmas -/

/-- A word that matches at no position from `M` on has frequency `0`, so the sequence is not
normal. -/
theorem not_normal_of_no_match_from (s : ℕ → ℕ) (w : List ℕ) (hw : w ≠ []) (hwd : ∀ d ∈ w, d < 2)
    (M : ℕ) (hno : ∀ i ≥ M, ¬ MatchesAt s w i) : ¬ IsNormalSequence 2 s := by
  intro hN
  have hcount : ∀ n, countOccurrences w ((List.range n).map s) ≤ M := by
    intro n
    refine (card_filter_matchesAt_le s w hw n).1.trans ?_
    calc ((Finset.range n).filter (MatchesAt s w)).card
        ≤ (Finset.range M).card := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          by_contra hc
          exact hno i (by omega) hi.2
      _ = M := Finset.card_range M
  have hlim := hN w hw hwd
  have h0 : Filter.Tendsto (fun n => (countOccurrences w ((List.range n).map s) : ℝ) / n)
      Filter.atTop (nhds 0) := by
    have hm : Filter.Tendsto (fun n : ℕ => (M : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hm
    gcongr
    exact_mod_cast hcount n
  have := tendsto_nhds_unique hlim h0
  have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ w.length := by positivity
  exact (inv_pos.mpr hpos).ne' this

/-- Every `k ≥ 1` lies in a dyadic block. -/
theorem exists_pow_le_lt (k : ℕ) (hk : 1 ≤ k) : ∃ m, 2 ^ m ≤ k ∧ k < 2 * 2 ^ m := by
  refine ⟨Nat.log 2 k, Nat.pow_log_le_self 2 (by omega), ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  rwa [pow_succ, mul_comm] at this

/-- Frobenius for powers of two, in a commutative ring with `2 = 0`. -/
theorem add_pow_two_pow {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) (m : ℕ) :
    (a + b) ^ 2 ^ m = a ^ 2 ^ m + b ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (a ^ 2 ^ m * b ^ 2 ^ m) * h2

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-! ## The step map on `𝔽₂⟦X⟧` -/

-- The ring `𝔽₂⟦X⟧`.
local notation "𝕊" => PowerSeries (ZMod 2)

theorem two_eq_zero : (2 : 𝕊) = 0 := by
  haveI : CharP 𝕊 2 := charP_of_injective_algebraMap PowerSeries.C_injective 2
  exact CharTwo.two_eq_zero

/-- Drop the constant term and divide by `X`. -/
noncomputable def shift (f : 𝕊) : 𝕊 := PowerSeries.mk fun n => coeff (n + 1) f

theorem X_mul_shift (f : 𝕊) (h : constantCoeff f = 0) : X * shift f = f := by
  have h1 := eq_X_mul_shift_add_const f
  rw [h, map_zero, add_zero] at h1
  exact h1.symm

/-- The accelerated `q f + 1` map on `𝔽₂⟦X⟧`. -/
noncomputable def step (q f : 𝕊) : 𝕊 :=
  if constantCoeff f = 0 then shift f else shift (q * f + 1)

theorem X_mul_step_of_even (q : 𝕊) {f : 𝕊} (hf : constantCoeff f = 0) :
    X * step q f = f := by
  rw [step, if_pos hf, X_mul_shift f hf]

theorem X_mul_step_of_odd {q f : 𝕊} (hq : constantCoeff q = 1) (hf : constantCoeff f = 1) :
    X * step q f = q * f + 1 := by
  rw [step, if_neg (by rw [hf]; exact one_ne_zero)]
  apply X_mul_shift
  rw [map_add, map_mul, hq, hf, map_one]
  decide

theorem step_of_even (q : 𝕊) {f g : 𝕊} (hf : constantCoeff f = 0) (hg : X * g = f) :
    step q f = g :=
  X_mul_cancel ((X_mul_step_of_even q hf).trans hg.symm)

theorem step_of_odd {q f g : 𝕊} (hq : constantCoeff q = 1) (hf : constantCoeff f = 1)
    (hg : X * g = q * f + 1) : step q f = g :=
  X_mul_cancel ((X_mul_step_of_odd hq hf).trans hg.symm)

/-- The orbit of `f`. -/
noncomputable def orb (q f : 𝕊) (k : ℕ) : 𝕊 := (step q)^[k] f

/-- The itinerary of `f`: the constant terms along the orbit. -/
noncomputable def itin (q f : 𝕊) (k : ℕ) : Bool := decide (constantCoeff (orb q f k) = 1)

theorem orb_zero (q f : 𝕊) : orb q f 0 = f := rfl

theorem orb_succ (q f : 𝕊) (k : ℕ) : orb q f (k + 1) = step q (orb q f k) :=
  Function.iterate_succ_apply' _ _ _

theorem itin_false {q f : 𝕊} {k : ℕ} (h : constantCoeff (orb q f k) = 0) :
    itin q f k = false := by
  simp [itin, h]

theorem itin_true {q f : 𝕊} {k : ℕ} (h : constantCoeff (orb q f k) = 1) :
    itin q f k = true := by
  simp [itin, h]

/-- The iterates form an orbit in the relational sense. -/
theorem isOrbitAt_orb (q f : 𝕊) (hq : constantCoeff q = 1) :
    IsOrbitAt X q 1 (orb q f) (itin q f) := by
  intro k
  rw [orb_succ]
  rcases zmod_two_cases (constantCoeff (orb q f k)) with h | h
  · rw [itin_false h, X_mul_step_of_even q h]; simp
  · rw [itin_true h, X_mul_step_of_odd hq h]; simp

/-- A repeat propagates. -/
theorem orb_add_of_eq (q f : 𝕊) {i j : ℕ} (h : orb q f i = orb q f j) (t : ℕ) :
    orb q f (i + t) = orb q f (j + t) := by
  induction t with
  | zero => simpa using h
  | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, orb_succ, orb_succ, ih]

/-- If the orbit is not injective, two clocks at distance `p` (the period) carry the same point,
wherever the later one is placed beyond the repeat. -/
theorem exists_period_of_not_injective (q f : 𝕊) (h : ¬ Injective (orb q f)) :
    ∃ c p : ℕ, 0 < p ∧ p ≤ c ∧ ∀ n ≥ c, orb q f (n - p) = orb q f n := by
  unfold Injective at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  have main : ∀ i j, i < j → orb q f i = orb q f j →
      ∃ c p : ℕ, 0 < p ∧ p ≤ c ∧ ∀ n ≥ c, orb q f (n - p) = orb q f n := by
    intro i j hlt hij
    refine ⟨j, j - i, by omega, by omega, fun n hn => ?_⟩
    have := orb_add_of_eq q f hij (n - j)
    rwa [show i + (n - j) = n - (j - i) by omega, show j + (n - j) = n by omega] at this
  rcases lt_or_gt_of_ne hne with h | h
  · exact main i j h hij
  · exact main j i h hij.symm

/-! ## The irrational counterexample at `q = 1 + X` -/

open scoped Classical in
/-- `G = ∑ X^(2^i - 1) = 1 + X + X³ + X⁷ + ⋯`. -/
noncomputable def G : 𝕊 := PowerSeries.mk fun n => if ∃ i, n + 1 = 2 ^ i then 1 else 0

/-- The seed `F = X G = ∑ X^(2^i)`. -/
noncomputable def F : 𝕊 := X * G

theorem sq_eq_expand (f : 𝕊) : f ^ 2 = PowerSeries.expand 2 (by decide) f := by
  change f ^ 2 = MvPowerSeries.expand 2 _ f
  symm
  calc
    MvPowerSeries.expand 2 _ f =
        MvPowerSeries.map (frobenius (ZMod 2) 2) (MvPowerSeries.expand 2 (by decide) f) := by
      ext n
      simp
    _ = f ^ 2 := MvPowerSeries.map_frobenius_expand 2 (by decide)

/-- The defining equation of `G`. -/
theorem G_eq : X * G ^ 2 = G + 1 := by
  ext n
  rw [sq_eq_expand]
  cases n with
  | zero =>
    have h1 : ∃ i, 0 + 1 = 2 ^ i := ⟨0, rfl⟩
    simp only [coeff_zero_X_mul, map_add, G, coeff_mk, if_pos h1, coeff_zero_one]
    decide
  | succ n =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_expand, map_add, coeff_one,
      if_neg (Nat.succ_ne_zero n), add_zero]
    simp only [G, coeff_mk]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      obtain ⟨k, rfl⟩ := h2
      have hiff : (∃ i, 2 * k / 2 + 1 = 2 ^ i) ↔ ∃ i, 2 * k + 1 + 1 = 2 ^ i := by
        rw [Nat.mul_div_cancel_left k (by norm_num)]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨i, hi⟩
          cases i with
          | zero => rw [pow_zero] at hi; omega
          | succ i => exact ⟨i, by rw [pow_succ] at hi; omega⟩
      by_cases h : ∃ i, 2 * k / 2 + 1 = 2 ^ i
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · rw [if_neg h2, if_neg]
      rintro ⟨i, hi⟩
      cases i with
      | zero => rw [pow_zero] at hi; omega
      | succ i => exact h2 ⟨2 ^ i - 1, by rw [pow_succ] at hi; omega⟩

theorem constantCoeff_G : constantCoeff G = 1 := by
  have h1 : ∃ i, 0 + 1 = 2 ^ i := ⟨0, rfl⟩
  rw [← coeff_zero_eq_constantCoeff_apply, G, coeff_mk, if_pos h1]

/-- `F² = F + X`: the seed is a quadratic power series. -/
theorem F_eq : F ^ 2 = F + X := by
  rw [F]
  linear_combination (X : 𝕊) * G_eq

/-- The seed is algebraic over `𝔽₂[X]`. -/
theorem isAlgebraic_F : IsAlgebraic (Polynomial (ZMod 2)) F := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C Polynomial.X, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => AddMonoidAlgebra.coeff p 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_C] at this
  · rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply']
    simp only [Polynomial.coe_X, PowerSeries.map_X]
    linear_combination F_eq

/-- The map `q = 1 + X`. -/
noncomputable def q₁ : 𝕊 := 1 + X

theorem constantCoeff_q₁ : constantCoeff q₁ = 1 := by simp [q₁]

/-- `G³ - 1 = X (1 + X) G⁴`: the distance from `G³` to the odd fixed point `1`. -/
theorem G_cube : G ^ 3 = 1 + X * (1 + X) * G ^ 4 := by
  have e : X * (1 + X) * G ^ 4 = (X * G ^ 2) * (G ^ 2 + X * G ^ 2) := by ring
  rw [e, G_eq]
  linear_combination (-(G ^ 2 + G + 1)) * two_eq_zero

/-- `1 + ((1 + X) G²)² = (X G³)²`. -/
theorem G_six : 1 + (1 + X) ^ 2 * G ^ 4 = X ^ 2 * G ^ 6 := by
  have e1 : (1 + X) ^ 2 * G ^ 4 = (G ^ 2 + X * G ^ 2) ^ 2 := by ring
  have e2 : X ^ 2 * G ^ 6 = (X * G ^ 2) ^ 2 * G ^ 2 := by ring
  rw [e1, e2, G_eq]
  linear_combination (G ^ 2 + G + 1) * two_eq_zero

/-- End of phase A is the start of phase B. -/
theorem phaseA_last (m : ℕ) :
    G ^ (3 * 2 ^ m) = 1 + (1 + X) ^ 2 ^ m * X ^ 2 ^ m * G ^ (4 * 2 ^ m) := by
  rw [pow_mul, G_cube, add_pow_two_pow two_eq_zero 1 _ m, one_pow, mul_pow, mul_pow, ← pow_mul]
  ring

/-- End of phase B is the start of phase A of the next block. -/
theorem phaseB_last (m : ℕ) :
    1 + (1 + X) ^ (2 ^ m + 2 ^ m) * G ^ (4 * 2 ^ m) = X ^ 2 ^ (m + 1) * G ^ (3 * 2 ^ (m + 1)) := by
  have e1 : (1 + X) ^ (2 ^ m + 2 ^ m) * G ^ (4 * 2 ^ m) = ((1 + X) ^ 2 * G ^ 4) ^ 2 ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    ring
  have e2 : X ^ 2 ^ (m + 1) * G ^ (3 * 2 ^ (m + 1)) = (X ^ 2 * G ^ 6) ^ 2 ^ m := by
    ring
  rw [e1, e2, ← G_six, add_pow_two_pow two_eq_zero 1 _ m, one_pow]

/-- The two phases of block `m`, given its starting point. -/
theorem orbF_chain (m : ℕ)
    (hstart : orb q₁ F (2 * 2 ^ m) = X ^ 2 ^ m * G ^ (3 * 2 ^ m)) :
    (∀ j i, j + i = 2 ^ m → orb q₁ F (2 * 2 ^ m + j) = X ^ i * G ^ (3 * 2 ^ m)) ∧
    (∀ j i, j + i = 2 ^ m →
      orb q₁ F (3 * 2 ^ m + j) = 1 + (1 + X) ^ (2 ^ m + j) * X ^ i * G ^ (4 * 2 ^ m)) := by
  have hA : ∀ j i, j + i = 2 ^ m → orb q₁ F (2 * 2 ^ m + j) = X ^ i * G ^ (3 * 2 ^ m) := by
    intro j
    induction j with
    | zero => intro i hi; rw [Nat.zero_add] at hi; rw [hi, Nat.add_zero]; exact hstart
    | succ j ih =>
      intro i hi
      have h := ih (i + 1) (by omega)
      have hs : orb q₁ F (2 * 2 ^ m + (j + 1)) = step q₁ (orb q₁ F (2 * 2 ^ m + j)) :=
        orb_succ _ _ _
      rw [hs, h]
      refine step_of_even _ ?_ ?_
      · simp
      · ring
  refine ⟨hA, ?_⟩
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [Nat.zero_add] at hi
    have h := hA (2 ^ m) 0 (by omega)
    rw [show 3 * 2 ^ m + 0 = 2 * 2 ^ m + 2 ^ m by ring, h, hi, pow_zero, one_mul, Nat.add_zero]
    exact phaseA_last m
  | succ j ih =>
    intro i hi
    have h := ih (i + 1) (by omega)
    have hs : orb q₁ F (3 * 2 ^ m + (j + 1)) = step q₁ (orb q₁ F (3 * 2 ^ m + j)) :=
      orb_succ _ _ _
    rw [hs, h]
    refine step_of_odd constantCoeff_q₁ ?_ ?_
    · simp
    · rw [q₁]
      linear_combination (-1 : 𝕊) * two_eq_zero

/-- Block `m` starts at clock `2 · 2^m` at the point `X^(2^m) G^(3·2^m)`. -/
theorem orbF_start (m : ℕ) : orb q₁ F (2 * 2 ^ m) = X ^ 2 ^ m * G ^ (3 * 2 ^ m) := by
  induction m with
  | zero =>
    have h1 : orb q₁ F 1 = G := by
      rw [orb_succ, orb_zero]
      exact step_of_even _ (by simp [F]) rfl
    have h2 : orb q₁ F 2 = X * G ^ 3 := by
      rw [orb_succ, h1]
      refine step_of_odd constantCoeff_q₁ constantCoeff_G ?_
      rw [q₁]
      linear_combination (X * G + 1) * G_eq
    simpa using h2
  | succ m ih =>
    have h := (orbF_chain m ih).2 (2 ^ m) 0 (by omega)
    rw [show 2 * 2 ^ (m + 1) = 3 * 2 ^ m + 2 ^ m by ring, h, pow_zero, mul_one]
    exact phaseB_last m

/-- **Phase A**: for `j + i = 2^m`, the point at clock `2·2^m + j` is `X^i G^(3·2^m)`. -/
theorem orbF_A (m j i : ℕ) (h : j + i = 2 ^ m) :
    orb q₁ F (2 * 2 ^ m + j) = X ^ i * G ^ (3 * 2 ^ m) :=
  (orbF_chain m (orbF_start m)).1 j i h

/-- **Phase B**: for `j + i = 2^m`, the point at clock `3·2^m + j` is
`1 + (1 + X)^(2^m + j) X^i G^(4·2^m)`. -/
theorem orbF_B (m j i : ℕ) (h : j + i = 2 ^ m) :
    orb q₁ F (3 * 2 ^ m + j) = 1 + (1 + X) ^ (2 ^ m + j) * X ^ i * G ^ (4 * 2 ^ m) :=
  (orbF_chain m (orbF_start m)).2 j i h

/-- The itinerary of `F` is `0` on `[2·2^m, 3·2^m)`. -/
theorem itinF_false (m j : ℕ) (hj : j < 2 ^ m) : itin q₁ F (2 * 2 ^ m + j) = false := by
  obtain ⟨i, hi⟩ : ∃ i, j + (i + 1) = 2 ^ m := ⟨2 ^ m - j - 1, by omega⟩
  apply itin_false
  rw [orbF_A m j (i + 1) hi]
  simp

/-- The itinerary of `F` is `1` on `[3·2^m, 4·2^m)`.  Together with `itinF_false`: for `k ≥ 2`
the `k`-th itinerary digit of `F` is the second binary digit of `k`. -/
theorem itinF_true (m j : ℕ) (hj : j < 2 ^ m) : itin q₁ F (3 * 2 ^ m + j) = true := by
  obtain ⟨i, hi⟩ : ∃ i, j + (i + 1) = 2 ^ m := ⟨2 ^ m - j - 1, by omega⟩
  apply itin_true
  rw [orbF_B m j (i + 1) hi]
  simp

/-- The orbit of `F` under `q = 1 + X` never repeats. -/
theorem injective_orbF : Injective (orb q₁ F) := by
  by_contra hinj
  obtain ⟨c, p, hp, hpc, hper⟩ := exists_period_of_not_injective q₁ F hinj
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  have h := hper (3 * 2 ^ c + 0) (by omega)
  have h1 := itinF_true c 0 (by omega)
  have h2 := itinF_false c (2 ^ c - p) (by omega)
  rw [show 3 * 2 ^ c + 0 - p = 2 * 2 ^ c + (2 ^ c - p) by omega] at h
  rw [itin, h] at h2
  rw [itin] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem bits_eq_one {b : ℕ → Bool} {k : ℕ} (h : bits b k = 1) : b k = true := by
  cases hb : b k <;> simp_all [bits]

theorem bits_eq_zero {b : ℕ → Bool} {k : ℕ} (h : bits b k = 0) : b k = false := by
  cases hb : b k <;> simp_all [bits]

/-- The word `101` occurs in the itinerary of `F` at no position `≥ 2`. -/
theorem no_101_itinF (k : ℕ) (hk : 2 ≤ k) : ¬ MatchesAt (bits (itin q₁ F)) [1, 0, 1] k := by
  intro hm
  have h0 := bits_eq_one (hm 0 (by decide))
  have h1 := bits_eq_zero (hm 1 (by decide))
  have h2 := bits_eq_one (hm 2 (by decide))
  rw [Nat.add_zero] at h0
  obtain ⟨m, hm1, hm2⟩ := exists_pow_le_lt (k / 2) (by omega)
  have hpos := Nat.one_le_two_pow (n := m)
  by_cases hlt : k < 3 * 2 ^ m
  · have := itinF_false m (k - 2 * 2 ^ m) (by omega)
    rw [show 2 * 2 ^ m + (k - 2 * 2 ^ m) = k by omega, h0] at this
    exact Bool.noConfusion this
  · by_cases hlast : k + 1 < 4 * 2 ^ m
    · have := itinF_true m (k + 1 - 3 * 2 ^ m) (by omega)
      rw [show 3 * 2 ^ m + (k + 1 - 3 * 2 ^ m) = k + 1 by omega, h1] at this
      exact Bool.noConfusion this
    · have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have := itinF_false (m + 1) 1 (by omega)
      rw [show 2 * 2 ^ (m + 1) + 1 = k + 2 by omega, h2] at this
      exact Bool.noConfusion this

/-- The itinerary of `F` under `q = 1 + X` is not normal. -/
theorem not_normal_itinF : ¬ IsNormalSequence 2 (bits (itin q₁ F)) :=
  not_normal_of_no_match_from _ [1, 0, 1] (by simp) (by decide) 2 no_101_itinF

/-- **The irrational half of the sibling is false at `q = 1 + X`.**  The quadratic power series
`F = ∑ X^(2^i)` has a non-repeating orbit and a non-normal itinerary. -/
theorem not_charTwoDichotomyAt_one_add_X : ¬ CharTwoDichotomyAt (1 + Polynomial.X) 1 := by
  intro h
  have horb : IsOrbitAt (X : 𝕊) ((1 + Polynomial.X : Polynomial (ZMod 2)) : 𝕊)
      ((1 : Polynomial (ZMod 2)) : 𝕊) (orb q₁ F) (itin q₁ F) := by
    have := isOrbitAt_orb q₁ F constantCoeff_q₁
    simpa [q₁] using this
  rcases h _ _ horb isAlgebraic_F with h1 | h1
  · exact h1 injective_orbF
  · exact not_normal_itinF h1

/-! ## The rational half at `deg q ≤ 1` is true -/

/-- **The contracting regime.**  For `q` of degree at most `1` every polynomial orbit repeats:
the degree never exceeds `max (deg (o 0)) (deg d)`, and there are finitely many polynomials of
bounded degree over `𝔽₂`.  The sibling of `CollatzFamily.not_injective_of_unit`. -/
theorem not_injective_of_polynomial_orbit (q d : Polynomial (ZMod 2)) (hq : q.natDegree ≤ 1)
    (o : ℕ → Polynomial (ZMod 2)) (b : ℕ → Bool)
    (horb : IsOrbitAt Polynomial.X q d o b) : ¬ Injective o := by
  intro hinj
  set B := max (o 0).natDegree d.natDegree with hB
  have hbound : ∀ k, (o k).natDegree ≤ B := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      by_cases h0 : o (k + 1) = 0
      · rw [h0]; simp
      have hX : (Polynomial.X * o (k + 1)).natDegree = (o (k + 1)).natDegree + 1 := by
        rw [mul_comm, Polynomial.natDegree_mul_X h0]
      have h := horb k
      have hle : (Polynomial.X * o (k + 1)).natDegree ≤ B + 1 := by
        rw [h]
        split_ifs
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_mul_le).trans (by omega)
          · exact (le_max_right _ _).trans (Nat.le_succ _)
        · exact ih.trans (Nat.le_succ _)
      omega
  have hfin : (Set.range o).Finite := by
    have hsub : Set.range o ⊆ (Polynomial.degreeLT (ZMod 2) (B + 1) : Set (Polynomial (ZMod 2))) := by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le (hbound k))
    have hF : Finite (Polynomial.degreeLT (ZMod 2) (B + 1)) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv (ZMod 2) (B + 1)).toEquiv.symm
    exact (Set.finite_coe_iff.mp hF).subset hsub
  exact Set.infinite_range_of_injective hinj hfin

/-- A polynomial that is `X` times a power series is `X` times a polynomial. -/
theorem eq_coe_divX {r : Polynomial (ZMod 2)} {g : 𝕊} (h : X * g = (r : 𝕊)) :
    g = ((r.divX : Polynomial (ZMod 2)) : 𝕊) := by
  have h0 : r.coeff 0 = 0 := by
    have := congrArg (coeff 0) h
    rw [coeff_zero_X_mul, Polynomial.coeff_coe] at this
    exact this.symm
  have hr : r = Polynomial.X * r.divX := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add r, h0]
    simp [mul_comm]
  apply X_mul_cancel
  rw [h]
  conv_lhs => rw [hr]
  simp

/-- Clearing a denominator: if `Q · (o 0)` is a polynomial then `Q · o` is a polynomial orbit of
`q x + Q d`. -/
theorem exists_polynomial_orbit (q d P Q : Polynomial (ZMod 2)) (o : ℕ → 𝕊) (b : ℕ → Bool)
    (horb : IsOrbitAt (X : 𝕊) (q : 𝕊) (d : 𝕊) o b) (h0 : (Q : 𝕊) * o 0 = (P : 𝕊)) :
    ∃ p : ℕ → Polynomial (ZMod 2), (∀ k, ((p k : Polynomial (ZMod 2)) : 𝕊) = (Q : 𝕊) * o k) ∧
      IsOrbitAt Polynomial.X q (Q * d) p b := by
  have hex : ∀ k, ∃ pk : Polynomial (ZMod 2), ((pk : Polynomial (ZMod 2)) : 𝕊) = (Q : 𝕊) * o k := by
    intro k
    induction k with
    | zero => exact ⟨P, h0.symm⟩
    | succ k ih =>
      obtain ⟨pk, hpk⟩ := ih
      refine ⟨(if b k then q * pk + Q * d else pk).divX, (eq_coe_divX ?_).symm⟩
      have h := horb k
      calc X * ((Q : 𝕊) * o (k + 1)) = (Q : 𝕊) * (X * o (k + 1)) := by ring
        _ = (Q : 𝕊) * (if b k then (q : 𝕊) * o k + (d : 𝕊) else o k) := by rw [h]
        _ = ((if b k then q * pk + Q * d else pk : Polynomial (ZMod 2)) : 𝕊) := by
          cases b k
          · simp [hpk]
          · simp only [if_true, Polynomial.coe_add, Polynomial.coe_mul, hpk]; ring
  choose p hp using hex
  refine ⟨p, hp, fun k => ?_⟩
  apply Polynomial.coe_injective (R := ZMod 2)
  have h := horb k
  calc ((Polynomial.X * p (k + 1) : Polynomial (ZMod 2)) : 𝕊)
      = (Q : 𝕊) * (X * o (k + 1)) := by
        rw [Polynomial.coe_mul, Polynomial.coe_X, hp]; ring
    _ = (Q : 𝕊) * (if b k then (q : 𝕊) * o k + (d : 𝕊) else o k) := by rw [h]
    _ = ((if b k then q * p k + Q * d else p k : Polynomial (ZMod 2)) : 𝕊) := by
      cases b k
      · simp [hp]
      · simp only [if_true, Polynomial.coe_add, Polynomial.coe_mul, hp]; ring

/-- **The rational half at `deg q ≤ 1`, in full.**  The orbit of a rational function repeats.
With `not_charTwoDichotomyAt_one_add_X`: at `q = 1 + X` the sibling dichotomy is true on rational
seeds and false on irrational algebraic ones. -/
theorem not_injective_of_rational_seed (q d : Polynomial (ZMod 2)) (hq : q.natDegree ≤ 1)
    (o : ℕ → 𝕊) (b : ℕ → Bool) (horb : IsOrbitAt (X : 𝕊) (q : 𝕊) (d : 𝕊) o b)
    (P Q : Polynomial (ZMod 2)) (hQ : Q ≠ 0) (h0 : (Q : 𝕊) * o 0 = (P : 𝕊)) :
    ¬ Injective o := by
  obtain ⟨p, hp, hporb⟩ := exists_polynomial_orbit q d P Q o b horb h0
  intro hinj
  apply not_injective_of_polynomial_orbit q (Q * d) hq p b hporb
  intro i j hij
  apply hinj
  have hQ' : (Q : 𝕊) ≠ 0 := by
    intro h
    exact hQ (Polynomial.coe_injective (R := ZMod 2) (by rw [h, Polynomial.coe_zero]))
  have : (Q : 𝕊) * o i = (Q : 𝕊) * o j := by rw [← hp, ← hp, hij]
  exact mul_left_cancel₀ hQ' this

/-- The seed `F = ∑ X^(2^i)` is not a rational function: its orbit under `q = 1 + X` never
repeats, and the orbit of a rational function does. -/
theorem F_irrational :
    ¬ ∃ P Q : Polynomial (ZMod 2), Q ≠ 0 ∧ (Q : 𝕊) * F = (P : 𝕊) := by
  rintro ⟨P, Q, hQ, h⟩
  have horb : IsOrbitAt (X : 𝕊) ((1 + Polynomial.X : Polynomial (ZMod 2)) : 𝕊)
      ((1 : Polynomial (ZMod 2)) : 𝕊) (orb q₁ F) (itin q₁ F) := by
    have := isOrbitAt_orb q₁ F constantCoeff_q₁
    simpa [q₁] using this
  have hdeg : (1 + Polynomial.X : Polynomial (ZMod 2)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact not_injective_of_rational_seed _ _ hdeg _ _ horb P Q hQ h injective_orbF

/-! ## The rational counterexample at `q = (1 + X)²` -/

/-- The map `q = (1 + X)²`. -/
noncomputable def q₂ : 𝕊 := (1 + X) ^ 2

theorem constantCoeff_q₂ : constantCoeff q₂ = 1 := by simp [q₂]

/-- `D = 1 + X + X²`; the odd branch of `q₂` has fixed point `1 / D`. -/
noncomputable def D : 𝕊 := 1 + X + X ^ 2

theorem constantCoeff_D : constantCoeff D = 1 := by simp [D]

theorem D_ne_zero : D ≠ 0 := by
  intro h
  have := constantCoeff_D
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The polynomial seed `1 + X + X³`. -/
noncomputable def P : 𝕊 := 1 + X + X ^ 3

theorem X_mul_D : X * D = 1 + (1 + X) ^ 3 := by
  rw [D]
  linear_combination (-(1 + X + X ^ 2 : 𝕊)) * two_eq_zero

theorem one_add_X_mul_D : (1 + X) * D = 1 + X ^ 3 := by
  rw [D]
  linear_combination (X + X ^ 2 : 𝕊) * two_eq_zero

/-- End of phase I: dividing by `X` lands on the first point of phase II. -/
theorem phaseI_last (m e : ℕ) (he : e + 1 = 2 ^ (m + 1)) :
    D * (X * (1 + (1 + X) ^ 3 * X ^ e * D ^ e)) = 1 + (1 + X) ^ (3 * 2 ^ (m + 1) + 3) := by
  have e1 : D * (X * (1 + (1 + X) ^ 3 * X ^ e * D ^ e)) =
      X * D + (1 + X) ^ 3 * (X * D) ^ (e + 1) := by ring
  rw [e1, he, X_mul_D, add_pow_two_pow two_eq_zero 1 ((1 + X) ^ 3) (m + 1), one_pow, ← pow_mul]
  linear_combination ((1 + X) ^ 3 : 𝕊) * two_eq_zero

/-- End of phase II is the start of phase I of the next block. -/
theorem phaseII_last (m e : ℕ) (he : e + 1 = 2 ^ (m + 1)) :
    D * (1 + (1 + X) ^ (e + 2) * X ^ 1 * D ^ e) = 1 + (1 + X) * X ^ (3 * 2 ^ (m + 1) + 1) := by
  have e1 : D * (1 + (1 + X) ^ (e + 2) * X ^ 1 * D ^ e) =
      D + X * (1 + X) * ((1 + X) * D) ^ (e + 1) := by rw [mul_pow]; ring
  rw [e1, he, one_add_X_mul_D, add_pow_two_pow two_eq_zero 1 (X ^ 3) (m + 1), one_pow, ← pow_mul,
    D]
  linear_combination (X + X ^ 2 : 𝕊) * two_eq_zero

/-- Phase I of block `m` (`2^m = n + 1`), given its starting point. -/
theorem orbP_chain_I (n : ℕ)
    (hstart : D * orb q₂ P (5 * n) = 1 + (1 + X) * X ^ (3 * n + 4)) :
    ∀ t s, t + s = 3 * n + 4 →
      D * orb q₂ P (5 * n + t) = 1 + (1 + X) ^ (2 * t + 1) * X ^ s := by
  intro t
  induction t with
  | zero => intro s hs; rw [Nat.zero_add] at hs; rw [hs]; simpa using hstart
  | succ t ih =>
    intro s hs
    have h := ih (s + 1) (by omega)
    have hodd : constantCoeff (orb q₂ P (5 * n + t)) = 1 := by
      have := congrArg constantCoeff h
      simpa [constantCoeff_D] using this
    have hg : X * step q₂ (orb q₂ P (5 * n + t)) = (1 + X) ^ 2 * orb q₂ P (5 * n + t) + 1 :=
      X_mul_step_of_odd constantCoeff_q₂ hodd
    have hs : orb q₂ P (5 * n + (t + 1)) = step q₂ (orb q₂ P (5 * n + t)) := orb_succ _ _ _
    rw [hs]
    apply X_mul_cancel
    rw [D] at h ⊢
    linear_combination (1 + X + X ^ 2 : 𝕊) * hg + ((1 + X) ^ 2 : 𝕊) * h +
      (1 + X + X ^ 2 : 𝕊) * two_eq_zero

/-- A phase II point is followed by a phase III point. -/
theorem step_II (a e : ℕ) (u : 𝕊) :
    step q₂ (1 + (1 + X) ^ a * X ^ (e + 2) * u) = X + (1 + X) ^ (a + 2) * X ^ (e + 1) * u := by
  refine step_of_odd constantCoeff_q₂ (by simp) ?_
  rw [q₂]
  linear_combination (-(1 + X : 𝕊)) * two_eq_zero

/-- A phase III point is followed by a phase II point. -/
theorem step_III (a e : ℕ) (u : 𝕊) :
    step q₂ (X + (1 + X) ^ a * X ^ (e + 1) * u) = 1 + (1 + X) ^ a * X ^ e * u := by
  refine step_of_even _ (by simp) ?_
  ring

/-- Phases II and III of block `m` (`2^m = n + 1`), given phase I. -/
theorem orbP_chain_II (m n : ℕ) (hn : 2 ^ m = n + 1)
    (hI : D * orb q₂ P (5 * n + (3 * n + 4)) = 1 + (1 + X) ^ (2 * (3 * n + 4) + 1) * X ^ 0) :
    ∀ j i, j + i = n →
      orb q₂ P (8 * n + 5 + 2 * j) =
        1 + (1 + X) ^ (2 * j + 3) * X ^ (2 * i + 1) * D ^ (2 * n + 1) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [Nat.zero_add] at hi
    subst hi
    have heven : constantCoeff (orb q₂ P (5 * i + (3 * i + 4))) = 0 := by
      have := congrArg constantCoeff hI
      simp only [map_mul, constantCoeff_D, one_mul, map_add, map_one, map_pow, constantCoeff_X,
        pow_zero, mul_one, add_zero, one_pow] at this
      rw [this]; decide
    rw [show 8 * i + 5 + 2 * 0 = 5 * i + (3 * i + 4) + 1 by ring, orb_succ]
    refine step_of_even _ heven ?_
    apply mul_left_cancel₀ D_ne_zero
    have hp : 2 * i + 1 + 1 = 2 ^ (m + 1) := by rw [pow_succ]; omega
    rw [hI, Nat.mul_zero, Nat.zero_add, phaseI_last m (2 * i + 1) hp, ← hp]
    ring
  | succ j ih =>
    intro i hi
    have h := ih (i + 1) (by omega)
    rw [show 8 * n + 5 + 2 * (j + 1) = 8 * n + 5 + 2 * j + 1 + 1 by ring, orb_succ, orb_succ, h,
      show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, step_II, step_III]
    ring

/-- Block `m` (`2^m = n + 1`) starts at clock `5 n` at the point `(1 + (1 + X) X^(3n+4)) / D`. -/
theorem orbP_start (m : ℕ) : ∀ n, 2 ^ m = n + 1 →
    D * orb q₂ P (5 * n) = 1 + (1 + X) * X ^ (3 * n + 4) := by
  induction m with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by simpa using hn.symm
    rw [Nat.mul_zero, orb_zero, D, P]
    linear_combination (X + X ^ 2 + X ^ 3 : 𝕊) * two_eq_zero
  | succ m ih =>
    intro n' hn'
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    obtain rfl : n' = 2 * n + 1 := by rw [pow_succ] at hn'; omega
    have hI := orbP_chain_I n (ih n hn) (3 * n + 4) 0 (by omega)
    have hII := orbP_chain_II m n hn hI n 0 (by omega)
    rw [show 5 * (2 * n + 1) = 8 * n + 5 + 2 * n by ring, hII]
    have hp : 2 * n + 1 + 1 = 2 ^ (m + 1) := by rw [pow_succ]; omega
    have := phaseII_last m (2 * n + 1) hp
    rw [← hp] at this
    rw [show 2 * n + 3 = 2 * n + 1 + 2 by ring, show 2 * 0 + 1 = 1 by norm_num, this]
    ring

/-- **Phase I**: for `2^m = n + 1` and `t + s = 3n + 4`, the point at clock `5n + t` is
`(1 + (1 + X)^(2t+1) X^s) / D`. -/
theorem orbP_I (m n t s : ℕ) (hn : 2 ^ m = n + 1) (hts : t + s = 3 * n + 4) :
    D * orb q₂ P (5 * n + t) = 1 + (1 + X) ^ (2 * t + 1) * X ^ s :=
  orbP_chain_I n (orbP_start m n hn) t s hts

/-- **Phase II**: for `2^m = n + 1` and `j + i = n`, the point at clock `8n + 5 + 2j` is
`1 + (1 + X)^(2j+3) X^(2i+1) D^(2n+1)`. -/
theorem orbP_II (m n j i : ℕ) (hn : 2 ^ m = n + 1) (hji : j + i = n) :
    orb q₂ P (8 * n + 5 + 2 * j) =
      1 + (1 + X) ^ (2 * j + 3) * X ^ (2 * i + 1) * D ^ (2 * n + 1) :=
  orbP_chain_II m n hn (orbP_I m n (3 * n + 4) 0 hn (by omega)) j i hji

/-- **Phase III**: for `2^m = n + 1` and `j + i + 1 = n`, the point at clock `8n + 6 + 2j` is
`X + (1 + X)^(2j+5) X^(2i+2) D^(2n+1)`. -/
theorem orbP_III (m n j i : ℕ) (hn : 2 ^ m = n + 1) (hji : j + i + 1 = n) :
    orb q₂ P (8 * n + 6 + 2 * j) =
      X + (1 + X) ^ (2 * j + 5) * X ^ (2 * i + 2) * D ^ (2 * n + 1) := by
  have h := orbP_II m n j (i + 1) hn (by omega)
  refine Eq.trans (b := X + (1 + X) ^ (2 * j + 3 + 2) * X ^ (2 * i + 1 + 1) * D ^ (2 * n + 1))
    ?_ (by ring)
  rw [show 8 * n + 6 + 2 * j = 8 * n + 5 + 2 * j + 1 by ring, orb_succ, h,
    show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, step_II]

/-- Phase I is odd except at its last clock. -/
theorem itinP_I (m n t : ℕ) (hn : 2 ^ m = n + 1) (ht : t ≤ 3 * n + 3) :
    itin q₂ P (5 * n + t) = true := by
  obtain ⟨s, hs⟩ : ∃ s, t + (s + 1) = 3 * n + 4 := ⟨3 * n + 3 - t, by omega⟩
  apply itin_true
  have := congrArg constantCoeff (orbP_I m n t (s + 1) hn hs)
  simpa [constantCoeff_D] using this

/-- The last clock of phase I is even. -/
theorem itinP_I_last (m n : ℕ) (hn : 2 ^ m = n + 1) : itin q₂ P (8 * n + 4) = false := by
  apply itin_false
  have := congrArg constantCoeff (orbP_I m n (3 * n + 4) 0 hn (by omega))
  rw [show 5 * n + (3 * n + 4) = 8 * n + 4 by ring] at this
  simp only [map_mul, constantCoeff_D, one_mul, map_add, map_one, map_pow, constantCoeff_X,
    pow_zero, mul_one, add_zero, one_pow] at this
  rw [this]; decide

/-- Phase II is odd. -/
theorem itinP_II (m n j : ℕ) (hn : 2 ^ m = n + 1) (hj : j ≤ n) :
    itin q₂ P (8 * n + 5 + 2 * j) = true := by
  apply itin_true
  rw [orbP_II m n j (n - j) hn (by omega)]
  simp

/-- The itinerary of `1 + X + X³` under `q = (1 + X)²` has no two consecutive zeros:
it is `1⁴ 0 · 1⁷ 0 1 0 · 1¹³ 0 (1 0)³ · 1²⁵ 0 (1 0)⁷ ⋯`. -/
theorem itinP_no_00 (k : ℕ) (h : itin q₂ P k = false) : itin q₂ P (k + 1) = true := by
  obtain ⟨m, hm1, hm2⟩ := exists_pow_le_lt ((k + 5) / 5) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  rw [hn] at hm1 hm2
  by_cases h1 : k ≤ 8 * n + 3
  · have := itinP_I m n (k - 5 * n) hn (by omega)
    rw [show 5 * n + (k - 5 * n) = k by omega, h] at this
    exact Bool.noConfusion this
  by_cases h2 : k = 8 * n + 4
  · subst h2
    have := itinP_II m n 0 hn (by omega)
    rwa [show 8 * n + 5 + 2 * 0 = 8 * n + 4 + 1 by ring] at this
  rcases Nat.even_or_odd' (k - (8 * n + 5)) with ⟨j, hj | hj⟩
  · have := itinP_II m n j hn (by omega)
    rw [show 8 * n + 5 + 2 * j = k by omega, h] at this
    exact Bool.noConfusion this
  · have := itinP_II m n (j + 1) hn (by omega)
    rwa [show 8 * n + 5 + 2 * (j + 1) = k + 1 by omega] at this

/-- The orbit of `1 + X + X³` under `q = (1 + X)²` never repeats. -/
theorem injective_orbP : Injective (orb q₂ P) := by
  by_contra hinj
  obtain ⟨c, p, hp, hpc, hper⟩ := exists_period_of_not_injective q₂ P hinj
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ c = n + 1 := ⟨2 ^ c - 1, by omega⟩
  have h := hper (8 * n + 4) (by omega)
  have h1 := itinP_I_last c n hn
  have h2 := itinP_I c n (3 * n + 4 - p) hn (by omega)
  rw [show 5 * n + (3 * n + 4 - p) = 8 * n + 4 - p by omega] at h2
  rw [itin, h] at h2
  rw [itin] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- The word `00` never occurs in the itinerary of `1 + X + X³`. -/
theorem no_00_itinP (k : ℕ) (_hk : 0 ≤ k) : ¬ MatchesAt (bits (itin q₂ P)) [0, 0] k := by
  intro hm
  have h0 := bits_eq_zero (hm 0 (by decide))
  have h1 := bits_eq_zero (hm 1 (by decide))
  rw [Nat.add_zero] at h0
  rw [itinP_no_00 k h0] at h1
  exact Bool.noConfusion h1

/-- The itinerary of `1 + X + X³` under `q = (1 + X)²` is not normal. -/
theorem not_normal_itinP : ¬ IsNormalSequence 2 (bits (itin q₂ P)) :=
  not_normal_of_no_match_from _ [0, 0] (by simp) (by decide) 0 no_00_itinP

/-- **The rational half of the sibling is false at `q = (1 + X)²`.**  The polynomial
`1 + X + X³` has a non-repeating orbit and a non-normal itinerary. -/
theorem not_charTwoDichotomyAt_sq : ¬ CharTwoDichotomyAt ((1 + Polynomial.X) ^ 2) 1 := by
  intro h
  have horb : IsOrbitAt (X : 𝕊) (((1 + Polynomial.X) ^ 2 : Polynomial (ZMod 2)) : 𝕊)
      ((1 : Polynomial (ZMod 2)) : 𝕊) (orb q₂ P) (itin q₂ P) := by
    have := isOrbitAt_orb q₂ P constantCoeff_q₂
    simpa [q₂] using this
  have halg : IsAlgebraic (Polynomial (ZMod 2)) (orb q₂ P 0) := by
    have hP : orb q₂ P 0 =
        algebraMap (Polynomial (ZMod 2)) 𝕊 (1 + Polynomial.X + Polynomial.X ^ 3) := by
      rw [orb_zero, P, PowerSeries.algebraMap_apply']
      simp
    rw [hP]
    exact isAlgebraic_algebraMap _
  rcases h _ _ horb halg with h1 | h1
  · exact h1 injective_orbP
  · exact not_normal_itinP h1

/-! ## The carry-free shadow -/

/-- `2 = 0` in `𝔽₂[X]`. -/
theorem two_eq_zero_poly : (2 : Polynomial (ZMod 2)) = 0 := by
  haveI : CharP (Polynomial (ZMod 2)) 2 :=
    charP_of_injective_algebraMap Polynomial.C_injective 2
  exact CharTwo.two_eq_zero

/-- **The carry-free shadow** of `q = ∑ qᵢ 2ⁱ`: the polynomial `∑ qᵢ Xⁱ` over `𝔽₂`.  The
dictionary `2 ↦ X` sends the `qx + 1` map on `ℤ₂` to `f ↦ f / X ∣ (shadow q · f + 1) / X` on
`𝔽₂⟦X⟧`: the same rule on binary digits with every carry dropped.  The sum runs over
`i ≤ q`, which covers every bit of `q`. -/
noncomputable def shadow (q : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (q + 1), if q.testBit i then Polynomial.X ^ i else 0

/-- The shadow of `3 = 1 + 2` is `1 + X`. -/
theorem shadow_three : shadow 3 = 1 + Polynomial.X := by
  have h0 : Nat.testBit 3 0 = true := by decide
  have h1 : Nat.testBit 3 1 = true := by decide
  have h2 : Nat.testBit 3 2 = false := by decide
  have h3 : Nat.testBit 3 3 = false := by decide
  simp [shadow, Finset.sum_range_succ, h0, h1, h2, h3]

/-- The shadow of `5 = 1 + 4` is `1 + X² = (1 + X)²`. -/
theorem shadow_five : shadow 5 = (1 + Polynomial.X) ^ 2 := by
  have h0 : Nat.testBit 5 0 = true := by decide
  have h1 : Nat.testBit 5 1 = false := by decide
  have h2 : Nat.testBit 5 2 = true := by decide
  have h3 : Nat.testBit 5 3 = false := by decide
  have h4 : Nat.testBit 5 4 = false := by decide
  have h5 : Nat.testBit 5 5 = false := by decide
  simp only [shadow, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5,
    if_true, Bool.false_eq_true, if_false]
  linear_combination (-Polynomial.X) * two_eq_zero_poly

/-- **The carry-free shadow of the `3x + 1` dichotomy is false.**  Under `2 ↦ X` the map
`3x + 1` becomes `(1 + X) f + 1`, and the quadratic irrational `∑ X^(2^i)` has a
non-repeating orbit with a non-normal itinerary (`not_charTwoDichotomyAt_one_add_X`). -/
@[blueprint (title := "The carry-free shadow of the 3x+1 dichotomy is false")]
theorem not_charTwoDichotomyAt_shadow_three : ¬ CharTwoDichotomyAt (shadow 3) 1 := by
  rw [shadow_three]
  exact not_charTwoDichotomyAt_one_add_X

/-- **The carry-free shadow of the `5x + 1` dichotomy is false**, already on polynomial seeds
(`not_charTwoDichotomyAt_sq`). -/
@[blueprint (title := "The carry-free shadow of the 5x+1 dichotomy is false")]
theorem not_charTwoDichotomyAt_shadow_five : ¬ CharTwoDichotomyAt (shadow 5) 1 := by
  rw [shadow_five]
  exact not_charTwoDichotomyAt_sq

/-! ## Rational seeds: a repeating orbit forces a rational seed -/

/-- `f` is a rational power series. -/
def IsRatSeries (f : 𝕊) : Prop :=
  ∃ P Q : Polynomial (ZMod 2), Q ≠ 0 ∧ (Q : 𝕊) * f = (P : 𝕊)

theorem constantCoeff_coe_of_coeff {q₀ : Polynomial (ZMod 2)} (hq : q₀.coeff 0 = 1) :
    constantCoeff (q₀ : 𝕊) = 1 := by
  rw [Polynomial.constantCoeff_coe, hq]

/-- The affine form of an orbit: `X^k · o_k = A · o_0 + E` with polynomials `A`, `E` and
`A(0) = 1` (`A` is the power `q^t` of the multiplier, `t` the number of odd steps). -/
theorem orb_affine (q₀ : Polynomial (ZMod 2)) (hq : q₀.coeff 0 = 1) (f : 𝕊) (k : ℕ) :
    ∃ A E : Polynomial (ZMod 2), A.coeff 0 = 1 ∧
      X ^ k * orb (q₀ : 𝕊) f k = (A : 𝕊) * f + (E : 𝕊) := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp [orb_zero]⟩
  | succ k ih =>
    obtain ⟨A, E, hA, h⟩ := ih
    rw [orb_succ]
    rcases zmod_two_cases (constantCoeff (orb (q₀ : 𝕊) f k)) with h0 | h0
    · refine ⟨A, E, hA, ?_⟩
      calc X ^ (k + 1) * step (q₀ : 𝕊) (orb (q₀ : 𝕊) f k)
          = X ^ k * (X * step (q₀ : 𝕊) (orb (q₀ : 𝕊) f k)) := by ring
        _ = X ^ k * orb (q₀ : 𝕊) f k := by rw [X_mul_step_of_even _ h0]
        _ = (A : 𝕊) * f + (E : 𝕊) := h
    · refine ⟨q₀ * A, q₀ * E + Polynomial.X ^ k, ?_, ?_⟩
      · rw [Polynomial.mul_coeff_zero, hq, hA, one_mul]
      · calc X ^ (k + 1) * step (q₀ : 𝕊) (orb (q₀ : 𝕊) f k)
            = X ^ k * (X * step (q₀ : 𝕊) (orb (q₀ : 𝕊) f k)) := by ring
          _ = X ^ k * ((q₀ : 𝕊) * orb (q₀ : 𝕊) f k + 1) := by
            rw [X_mul_step_of_odd (constantCoeff_coe_of_coeff hq) h0]
          _ = (q₀ : 𝕊) * (X ^ k * orb (q₀ : 𝕊) f k) + X ^ k := by ring
          _ = ((q₀ * A : Polynomial (ZMod 2)) : 𝕊) * f
                + ((q₀ * E + Polynomial.X ^ k : Polynomial (ZMod 2)) : 𝕊) := by
            rw [h]
            simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow,
              Polynomial.coe_X]
            ring

/-- **A repeating orbit has a rational seed** (any polynomial multiplier with constant term
`1`).  A repeat `o_i = o_(i+p)` gives `(X^p + A) o_i = E`, and `X^p + A` has constant term `1`;
then `X^i o_i = A' o_0 + E'` clears to a rational `o_0`.  Contrapositive: the orbit of an
irrational seed never repeats. -/
theorem isRatSeries_of_not_injective (q₀ : Polynomial (ZMod 2)) (hq : q₀.coeff 0 = 1) (f : 𝕊)
    (h : ¬ Injective (orb (q₀ : 𝕊) f)) : IsRatSeries f := by
  obtain ⟨c, p, hp, hpc, hper⟩ := exists_period_of_not_injective _ f h
  have hg : orb (q₀ : 𝕊) (orb (q₀ : 𝕊) f (c - p)) p = orb (q₀ : 𝕊) f (c - p) := by
    have e : orb (q₀ : 𝕊) (orb (q₀ : 𝕊) f (c - p)) p = orb (q₀ : 𝕊) f c := by
      simp only [orb]
      rw [← Function.iterate_add_apply, show p + (c - p) = c by omega]
    rw [e]
    exact (hper c le_rfl).symm
  obtain ⟨A, E, hA, e1⟩ := orb_affine q₀ hq (orb (q₀ : 𝕊) f (c - p)) p
  rw [hg] at e1
  obtain ⟨A', E', hA', e2⟩ := orb_affine q₀ hq f (c - p)
  refine ⟨Polynomial.X ^ (c - p) * E + (Polynomial.X ^ p + A) * E',
    (Polynomial.X ^ p + A) * A', ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun r => AddMonoidAlgebra.coeff r 0) h0
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_pow, hA, hA',
      Polynomial.coeff_zero] at h1
    rw [if_neg (by omega)] at h1
    exact absurd h1 (by decide)
  · simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
    linear_combination (X : 𝕊) ^ (c - p) * e1 - ((X : 𝕊) ^ p + (A : 𝕊)) * e2 +
      (-(((X : 𝕊) ^ p + (A : 𝕊)) * (E' : 𝕊)) +
        (X : 𝕊) ^ (c - p) * (A : 𝕊) * orb (q₀ : 𝕊) f (c - p)) * two_eq_zero

/-! ## Frobenius: every square multiplier fails -/

theorem constantCoeff_sq_eq (f : 𝕊) : constantCoeff (f ^ 2) = constantCoeff f := by
  rw [map_pow]
  rcases zmod_two_cases (constantCoeff f) with h | h <;> rw [h] <;> decide

theorem step_X_mul (q g : 𝕊) : step q (X * g) = g :=
  step_of_even q (by simp) rfl

/-- **Frobenius intertwines `q` and `q²`.**  One step of `q²` on `f²` lands on
`X · (step q f)²`, whatever the parity of `f`. -/
theorem step_sq_mid {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) :
    step (q ^ 2) (f ^ 2) = X * step q f ^ 2 := by
  rcases zmod_two_cases (constantCoeff f) with hf | hf
  · have hs : step q f = shift f := by rw [step, if_pos hf]
    rw [hs]
    refine step_of_even _ (by rw [constantCoeff_sq_eq, hf]) ?_
    have := X_mul_shift f hf
    calc X * (X * shift f ^ 2) = (X * shift f) ^ 2 := by ring
      _ = f ^ 2 := by rw [this]
  · have hq2 : constantCoeff (q ^ 2) = 1 := by rw [map_pow, hq, one_pow]
    refine step_of_odd hq2 (by rw [constantCoeff_sq_eq, hf]) ?_
    have hu := X_mul_step_of_odd hq hf
    linear_combination (X * step q f + q * f + 1) * hu + q * f * two_eq_zero

theorem step_step_sq {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) :
    step (q ^ 2) (step (q ^ 2) (f ^ 2)) = step q f ^ 2 := by
  rw [step_sq_mid hq, step_X_mul]

/-- The orbit of `f²` under `q²` at even clocks is the square of the orbit of `f` under `q`. -/
theorem orb_sq {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) (k : ℕ) :
    orb (q ^ 2) (f ^ 2) (2 * k) = orb q f k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, orb_succ, orb_succ, ih, step_step_sq hq,
      ← orb_succ]

/-- At odd clocks the orbit of `f²` under `q²` is `X` times a square. -/
theorem orb_sq_odd {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) (k : ℕ) :
    orb (q ^ 2) (f ^ 2) (2 * k + 1) = X * orb q f (k + 1) ^ 2 := by
  rw [orb_succ, orb_sq hq, step_sq_mid hq, ← orb_succ]

/-- The itinerary of `f²` under `q²` is `0` at every odd clock: it is `b₀ 0 b₁ 0 b₂ 0 ⋯`
for the itinerary `b` of `f` under `q`. -/
theorem itin_sq_odd {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) (k : ℕ) :
    itin (q ^ 2) (f ^ 2) (2 * k + 1) = false := by
  apply itin_false
  rw [orb_sq_odd hq]
  simp

/-- The word `11` never occurs in the itinerary of a square under a square multiplier. -/
theorem no_11_itin_sq {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) (k : ℕ) :
    ¬ MatchesAt (bits (itin (q ^ 2) (f ^ 2))) [1, 1] k := by
  intro hm
  have h0 := bits_eq_one (hm 0 (by decide))
  have h1 := bits_eq_one (hm 1 (by decide))
  rw [Nat.add_zero] at h0
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [itin_sq_odd hq] at h1
    exact Bool.noConfusion h1
  · rw [itin_sq_odd hq] at h0
    exact Bool.noConfusion h0

/-- **No square seed has a normal itinerary under a square multiplier.** -/
theorem not_normal_itin_sq {q : 𝕊} (hq : constantCoeff q = 1) (f : 𝕊) :
    ¬ IsNormalSequence 2 (bits (itin (q ^ 2) (f ^ 2))) :=
  not_normal_of_no_match_from _ [1, 1] (by simp) (by decide) 0 (fun k _ => no_11_itin_sq hq f k)

/-- `(F²)² = F² + X²`. -/
theorem F_sq_eq : (F ^ 2) ^ 2 = F ^ 2 + X ^ 2 := by
  rw [F_eq]
  linear_combination F_eq + (F * X) * two_eq_zero

theorem isAlgebraic_F_sq : IsAlgebraic (Polynomial (ZMod 2)) (F ^ 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (Polynomial.X ^ 2), ?_, ?_⟩
  · intro h
    have := congrArg (fun p => AddMonoidAlgebra.coeff p 2) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C] at this
    simp at this
  · rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply']
    simp only [map_pow, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.map_X]
    linear_combination F_sq_eq

theorem F_sq_irrational : ¬ IsRatSeries (F ^ 2) := by
  rintro ⟨P, Q, hQ, h⟩
  apply F_irrational
  refine ⟨P + Q * Polynomial.X, Q, hQ, ?_⟩
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X]
  rw [F_eq] at h
  linear_combination h - (Q : 𝕊) * X * two_eq_zero

/-- **Every square multiplier fails the sibling dichotomy.**  For every `q ∈ 𝔽₂[X]` with
constant term `1`, the algebraic irrational `F² = ∑ X^(2^(i+1))` has a non-repeating orbit under
`q²` whose itinerary avoids `11`.  The mechanism is Frobenius alone: `f ↦ f²` carries the
`q`-orbit of `f` onto the even clocks of the `q²`-orbit of `f²` (`orb_sq`) and forces a `0` at
every odd clock (`itin_sq_odd`).  Under the carry-free dictionary this covers the shadow of every
`q` whose binary digits sit only in even positions (`5 = 1 + 4`, `17`, `21 = 1 + 4 + 16`, …);
the ring `ℤ₂` has no such endomorphism. -/
@[blueprint (title := "Every square multiplier fails the characteristic-2 dichotomy")]
theorem not_charTwoDichotomyAt_sq_mul (q : Polynomial (ZMod 2)) (hq : q.coeff 0 = 1) :
    ¬ CharTwoDichotomyAt (q ^ 2) 1 := by
  intro h
  have hq' : constantCoeff (q : 𝕊) = 1 := constantCoeff_coe_of_coeff hq
  have hq2 : constantCoeff ((q : 𝕊) ^ 2) = 1 := by rw [map_pow, hq', one_pow]
  have hc : ((q ^ 2 : Polynomial (ZMod 2)) : 𝕊) = (q : 𝕊) ^ 2 := Polynomial.coe_pow 2
  have horb : IsOrbitAt (X : 𝕊) ((q ^ 2 : Polynomial (ZMod 2)) : 𝕊)
      ((1 : Polynomial (ZMod 2)) : 𝕊) (orb ((q : 𝕊) ^ 2) (F ^ 2))
      (itin ((q : 𝕊) ^ 2) (F ^ 2)) := by
    rw [hc, Polynomial.coe_one]
    exact isOrbitAt_orb _ _ hq2
  have hq2c : (q ^ 2).coeff 0 = 1 := by rw [pow_two, Polynomial.mul_coeff_zero, hq, one_mul]
  rcases h _ _ horb isAlgebraic_F_sq with h1 | h1
  · apply F_sq_irrational
    apply isRatSeries_of_not_injective (q ^ 2) hq2c
    rw [hc]
    exact h1
  · exact not_normal_itin_sq hq' F h1

/-! ## The shadow of `3`: no seed `f² + p` is normal

At `q = 1 + X` the step is `f ↦ shift f` or `f ↦ shift f + f`, two commuting additive maps, so
the orbit is `shift^z (sa^t g)` with `z`, `t` the numbers of even and odd steps so far (`orb_q₁`).
A polynomial dies once `z` exceeds its degree, squares are carried to squares at even `(z, t)`
(`L_sq`), and from a square the itinerary doubles (`orb_q₁_sq`, `itin_q₁_sq_odd`).  Hence the
itinerary of `f² + p` is eventually doubled, or eventually constant; it never contains `010`
late enough, and is not normal. -/

theorem shift_add (f g : 𝕊) : shift (f + g) = shift f + shift g := by
  ext n
  simp [shift, coeff_mk]

theorem shift_zero : shift (0 : 𝕊) = 0 := by
  ext n
  simp [shift]

theorem shift_one : shift (1 : 𝕊) = 0 := by
  ext n
  simp [shift, coeff_one]

theorem shift_X_mul (g : 𝕊) : shift (X * g) = g := by
  apply X_mul_cancel
  exact X_mul_shift _ (by simp)

/-- `shift (h²) = X · (shift h)²`. -/
theorem shift_sq (h : 𝕊) : shift (h ^ 2) = X * shift h ^ 2 := by
  have key : ∀ g : 𝕊, constantCoeff g = 0 → shift (g ^ 2) = X * shift g ^ 2 := by
    intro g hg
    apply X_mul_cancel
    rw [X_mul_shift _ (by rw [constantCoeff_sq_eq, hg])]
    calc g ^ 2 = (X * shift g) ^ 2 := by rw [X_mul_shift g hg]
      _ = X * (X * shift g ^ 2) := by ring
  rcases zmod_two_cases (constantCoeff h) with h0 | h0
  · exact key h h0
  · have h1 : constantCoeff (h + 1) = 0 := by rw [map_add, h0, map_one]; decide
    have e : h ^ 2 = (h + 1) ^ 2 + 1 := by linear_combination (-(h + 1)) * two_eq_zero
    have e2 : shift (h + 1) = shift h := by rw [shift_add, shift_one, add_zero]
    rw [e, shift_add, shift_one, add_zero, key _ h1, e2]

/-- The odd branch of `1 + X`: `sa f = shift f + f`. -/
noncomputable def sa (f : 𝕊) : 𝕊 := shift f + f

theorem step_q₁ (f : 𝕊) : step q₁ f = if constantCoeff f = 0 then shift f else sa f := by
  unfold step
  split_ifs with h
  · rfl
  · rw [show q₁ * f + 1 = X * f + f + 1 by rw [q₁]; ring, shift_add, shift_add, shift_X_mul,
      shift_one, add_zero, sa]
    ring

theorem shift_sa (f : 𝕊) : shift (sa f) = sa (shift f) := by
  simp only [sa, shift_add]

theorem sa_add (f g : 𝕊) : sa (f + g) = sa f + sa g := by
  simp only [sa, shift_add]
  ring

theorem sa_zero : sa 0 = 0 := by simp [sa, shift_zero]

theorem shift_shift_sq (h : 𝕊) : shift (shift (h ^ 2)) = shift h ^ 2 := by
  rw [shift_sq, shift_X_mul]

theorem sa_sa_sq (h : 𝕊) : sa (sa (h ^ 2)) = sa h ^ 2 := by
  simp only [sa, shift_add]
  rw [shift_sq, shift_X_mul]
  linear_combination (X * shift h ^ 2 - shift h * h) * two_eq_zero

/-- `L z t g = shift^z (sa^t g)`. -/
noncomputable def L (z t : ℕ) (g : 𝕊) : 𝕊 := shift^[z] (sa^[t] g)

theorem commute_shift_sa : Function.Commute shift sa := fun f => shift_sa f

theorem L_comm (z t : ℕ) (g : 𝕊) : L z t g = sa^[t] (shift^[z] g) :=
  (commute_shift_sa.iterate_iterate z t) g

theorem shift_iterate_add (z : ℕ) (f g : 𝕊) :
    shift^[z] (f + g) = shift^[z] f + shift^[z] g := by
  induction z generalizing f g with
  | zero => rfl
  | succ z ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, shift_add, ih]

theorem sa_iterate_add (t : ℕ) (f g : 𝕊) : sa^[t] (f + g) = sa^[t] f + sa^[t] g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, sa_add, ih]

theorem L_add (z t : ℕ) (f g : 𝕊) : L z t (f + g) = L z t f + L z t g := by
  simp only [L, sa_iterate_add, shift_iterate_add]

theorem coeff_shift_iterate (z n : ℕ) (f : 𝕊) : coeff n (shift^[z] f) = coeff (n + z) f := by
  induction z generalizing n with
  | zero => rfl
  | succ z ih =>
    rw [Function.iterate_succ_apply', shift, coeff_mk, ih, show n + 1 + z = n + (z + 1) by omega]

/-- A polynomial dies under `L z t` once `z` exceeds its degree. -/
theorem L_poly (z t : ℕ) (p : Polynomial (ZMod 2)) (hz : p.natDegree < z) :
    L z t (p : 𝕊) = 0 := by
  have h0 : shift^[z] (p : 𝕊) = 0 := by
    ext n
    rw [coeff_shift_iterate, Polynomial.coeff_coe, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [L_comm, h0]
  exact Function.iterate_fixed sa_zero t

theorem shift_iterate_sq (a : ℕ) (u : 𝕊) : shift^[2 * a] (u ^ 2) = (shift^[a] u) ^ 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, shift_shift_sq, ← Function.iterate_succ_apply' shift]

theorem sa_iterate_sq (c : ℕ) (u : 𝕊) : sa^[2 * c] (u ^ 2) = (sa^[c] u) ^ 2 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, sa_sa_sq, ← Function.iterate_succ_apply' sa]

/-- At even `(z, t)` a square stays a square. -/
theorem L_sq (a c : ℕ) (f : 𝕊) : L (2 * a) (2 * c) (f ^ 2) = (L a c f) ^ 2 := by
  rw [L, sa_iterate_sq, shift_iterate_sq, L]

/-- At `(odd, even)` the point is `X` times a square: its constant term is `0`. -/
theorem constantCoeff_L_odd (a c : ℕ) (f : 𝕊) :
    constantCoeff (L (2 * a + 1) (2 * c) (f ^ 2)) = 0 := by
  rw [L, Function.iterate_succ_apply', sa_iterate_sq, shift_iterate_sq, shift_sq]
  simp

/-- Number of steps `< k` with itinerary letter `v`. -/
def cnt (b : ℕ → Bool) (v : Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt b v k + if b k = v then 1 else 0

/-- **The orbit under `1 + X` is `L z t g`**, `z`, `t` the numbers of even and odd steps. -/
theorem orb_q₁ (g : 𝕊) (k : ℕ) :
    orb q₁ g k = L (cnt (itin q₁ g) false k) (cnt (itin q₁ g) true k) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orb_succ, step_q₁, ih]
    rcases zmod_two_cases (constantCoeff (orb q₁ g k)) with h0 | h0
    · have hb : itin q₁ g k = false := itin_false h0
      rw [ih] at h0
      rw [if_pos h0]
      simp [cnt, hb]
      rw [L, L, Function.iterate_succ_apply']
    · have hb : itin q₁ g k = true := itin_true h0
      rw [ih] at h0
      rw [if_neg (by rw [h0]; exact one_ne_zero)]
      simp [cnt, hb]
      rw [L_comm, L_comm, Function.iterate_succ_apply']

/-- From a square the `1 + X` orbit doubles: two steps of `h²` are one step of `h`, squared. -/
theorem step_step_q₁_sq (h : 𝕊) :
    step q₁ (step q₁ (h ^ 2)) = (step q₁ h) ^ 2 ∧
      constantCoeff (step q₁ (h ^ 2)) = constantCoeff h := by
  rcases zmod_two_cases (constantCoeff h) with h0 | h0
  · have h2 : constantCoeff (h ^ 2) = 0 := by rw [constantCoeff_sq_eq, h0]
    have e1 : step q₁ (h ^ 2) = X * shift h ^ 2 := by rw [step_q₁, if_pos h2, shift_sq]
    have e2 : constantCoeff (X * shift h ^ 2) = 0 := by simp
    refine ⟨?_, by rw [e1, e2, h0]⟩
    rw [e1, step_q₁, if_pos e2, shift_X_mul, step_q₁, if_pos h0]
  · have h2 : constantCoeff (h ^ 2) = 1 := by rw [constantCoeff_sq_eq, h0]
    have e1 : step q₁ (h ^ 2) = sa (h ^ 2) := by
      rw [step_q₁, if_neg (by rw [h2]; exact one_ne_zero)]
    have e2 : constantCoeff (sa (h ^ 2)) = 1 := by
      rw [sa, map_add, shift_sq, h2]
      simp
    refine ⟨?_, by rw [e1, e2, h0]⟩
    rw [e1, step_q₁, if_neg (by rw [e2]; exact one_ne_zero), sa_sa_sq, step_q₁,
      if_neg (by rw [h0]; exact one_ne_zero)]

theorem orb_q₁_sq (h : 𝕊) (j : ℕ) : orb q₁ (h ^ 2) (2 * j) = (orb q₁ h j) ^ 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, orb_succ, orb_succ, ih,
      (step_step_q₁_sq _).1, ← orb_succ]

/-- From a square the `1 + X` itinerary doubles: the letters at `2j` and `2j + 1` agree. -/
theorem itin_q₁_sq_odd (h : 𝕊) (j : ℕ) :
    itin q₁ (h ^ 2) (2 * j + 1) = itin q₁ (h ^ 2) (2 * j) := by
  simp only [itin]
  rw [orb_succ, orb_q₁_sq, (step_step_q₁_sq _).2, constantCoeff_sq_eq]

theorem orb_add (q g : 𝕊) (k n : ℕ) : orb q g (k + n) = orb q (orb q g k) n := by
  simp only [orb]
  rw [add_comm, Function.iterate_add_apply]

theorem itin_add (q g : 𝕊) (k n : ℕ) : itin q g (k + n) = itin q (orb q g k) n := by
  simp only [itin, orb_add]

/-- If the `1 + X` orbit reaches a square at clock `k`, the itinerary doubles from `k` on. -/
theorem itin_double_of_sq (g h : 𝕊) (k : ℕ) (hk : orb q₁ g k = h ^ 2) (j : ℕ) :
    itin q₁ g (k + (2 * j + 1)) = itin q₁ g (k + 2 * j) := by
  rw [itin_add q₁ g k (2 * j + 1), itin_add q₁ g k (2 * j), hk, itin_q₁_sq_odd]

/-- A tail doubled from clock `k` never contains `010` at a position `≥ k`. -/
theorem no_010_of_double (b : ℕ → Bool) (k : ℕ)
    (hd : ∀ j, b (k + (2 * j + 1)) = b (k + 2 * j)) (i : ℕ) (hi : k ≤ i) :
    ¬ MatchesAt (bits b) [0, 1, 0] i := by
  intro hm
  have h0 := bits_eq_zero (hm 0 (by decide))
  have h1 := bits_eq_one (hm 1 (by decide))
  have h2 := bits_eq_zero (hm 2 (by decide))
  rw [Nat.add_zero] at h0
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (i - k)
  · have := hd j
    rw [show k + (2 * j + 1) = i + 1 by omega, show k + 2 * j = i by omega, h1, h0] at this
    exact Bool.noConfusion this
  · have := hd (j + 1)
    rw [show k + (2 * (j + 1) + 1) = i + 2 by omega, show k + 2 * (j + 1) = i + 1 by omega,
      h1, h2] at this
    exact Bool.noConfusion this

/-- A normal binary sequence takes each value arbitrarily late. -/
theorem frequently_of_normal {b : ℕ → Bool} (hN : IsNormalSequence 2 (bits b)) (v : Bool)
    (N : ℕ) : ∃ j, N ≤ j ∧ b j = v := by
  by_contra hcon
  push Not at hcon
  refine not_normal_of_no_match_from (bits b) [if v then 1 else 0] (by simp)
    (by cases v <;> decide) N (fun i hi hm => ?_) hN
  have h := hm 0 (by simp)
  rw [Nat.add_zero] at h
  apply hcon i hi
  cases v <;> cases hbi : b i <;> simp_all [bits]

theorem cnt_mono (b : ℕ → Bool) (v : Bool) {k j : ℕ} (h : k ≤ j) : cnt b v k ≤ cnt b v j := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem cnt_unbounded {b : ℕ → Bool} (v : Bool) (hinf : ∀ N, ∃ j, N ≤ j ∧ b j = v) (M : ℕ) :
    ∃ k, M ≤ cnt b v k := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj, hbj⟩ := hinf k
    refine ⟨j + 1, ?_⟩
    have h1 : cnt b v (j + 1) = cnt b v j + 1 := by simp [cnt, hbj]
    have h2 := cnt_mono b v hj
    omega

theorem cnt_const {b : ℕ → Bool} {v : Bool} {k j : ℕ} (hkj : k ≤ j)
    (h : ∀ i, k ≤ i → i < j → b i ≠ v) : cnt b v j = cnt b v k := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · rfl
    · have hbj := h j (by omega) (by omega)
      have e : cnt b v (j + 1) = cnt b v j := by simp [cnt, hbj]
      rw [e, ih (by omega) (fun i hi hij => h i hi (by omega))]

/-- **Under the carry-free shadow of `3x + 1`, no seed `f² + p` has a normal itinerary**
(`f` any power series, `p` any polynomial).  Once more than `deg p` even steps have been taken the
polynomial part is gone (`L_poly`); the next clock at which both step counts are even carries a
square (`L_sq`), reached because an odd count of even steps forces an even step
(`constantCoeff_L_odd`) and an odd count of odd steps ends at the next odd step; from that square
the itinerary is doubled and avoids `010`.  The seeds include every root of `Y² + Y = h`,
`h ∈ X 𝔽₂[X]` (`not_normal_itin_q₁_of_artinSchreier`). -/
@[blueprint (title := "Under the shadow of 3x+1 no seed f^2 + p is normal")]
theorem not_normal_itin_q₁_of_eq (f g : 𝕊) (p : Polynomial (ZMod 2))
    (hg : g = f ^ 2 + (p : 𝕊)) : ¬ IsNormalSequence 2 (bits (itin q₁ g)) := by
  intro hN
  have horb : ∀ k, p.natDegree < cnt (itin q₁ g) false k →
      orb q₁ g k = L (cnt (itin q₁ g) false k) (cnt (itin q₁ g) true k) (f ^ 2) := by
    intro k hk
    rw [orb_q₁, hg, L_add, L_poly _ _ p, add_zero]
    rw [← hg]
    exact hk
  have stepB : ∀ k, p.natDegree < cnt (itin q₁ g) false k → Even (cnt (itin q₁ g) true k) →
      ∃ k', p.natDegree < cnt (itin q₁ g) false k' ∧ Even (cnt (itin q₁ g) false k') ∧
        Even (cnt (itin q₁ g) true k') := by
    intro k hk ht
    rcases Nat.even_or_odd (cnt (itin q₁ g) false k) with hz | hz
    · exact ⟨k, hk, hz, ht⟩
    · obtain ⟨a, ha⟩ := hz
      obtain ⟨c, hc⟩ := ht
      have hbk : itin q₁ g k = false := by
        apply itin_false
        rw [horb k hk, ha, hc, ← two_mul]
        exact constantCoeff_L_odd a c f
      have hz1 : cnt (itin q₁ g) false (k + 1) = cnt (itin q₁ g) false k + 1 := by
        simp [cnt, hbk]
      have ht1 : cnt (itin q₁ g) true (k + 1) = cnt (itin q₁ g) true k := by simp [cnt, hbk]
      exact ⟨k + 1, by omega, ⟨a + 1, by omega⟩, ⟨c, by omega⟩⟩
  have heven : ∃ k, p.natDegree < cnt (itin q₁ g) false k ∧ Even (cnt (itin q₁ g) false k) ∧
      Even (cnt (itin q₁ g) true k) := by
    obtain ⟨k₀, hk₀⟩ := cnt_unbounded false (frequently_of_normal hN false) (p.natDegree + 1)
    rcases Nat.even_or_odd (cnt (itin q₁ g) true k₀) with ht | ht
    · exact stepB k₀ (by omega) ht
    · classical
      have hex : ∃ j, k₀ ≤ j ∧ itin q₁ g j = true := frequently_of_normal hN true k₀
      have hj := Nat.find_spec hex
      have hmin : ∀ i, k₀ ≤ i → i < Nat.find hex → itin q₁ g i ≠ true :=
        fun i hi hij hbi => Nat.find_min hex hij ⟨hi, hbi⟩
      have htj := cnt_const hj.1 hmin
      have ht1 : cnt (itin q₁ g) true (Nat.find hex + 1) =
          cnt (itin q₁ g) true (Nat.find hex) + 1 := by simp [cnt, hj.2]
      have hz1 : cnt (itin q₁ g) false k₀ ≤ cnt (itin q₁ g) false (Nat.find hex + 1) :=
        cnt_mono _ _ (by omega)
      refine stepB (Nat.find hex + 1) (by omega) ?_
      rw [ht1, htj]
      exact ht.add_one
  obtain ⟨k, hk, ⟨a, ha⟩, ⟨c, hc⟩⟩ := heven
  have hsq : orb q₁ g k = (L a c f) ^ 2 := by
    rw [horb k hk, ha, hc, ← two_mul, ← two_mul, L_sq]
  exact not_normal_of_no_match_from _ [0, 1, 0] (by simp) (by decide) k
    (no_010_of_double _ k (itin_double_of_sq g _ k hsq)) hN

theorem not_normal_itin_q₁_sq_add (f : 𝕊) (p : Polynomial (ZMod 2)) :
    ¬ IsNormalSequence 2 (bits (itin q₁ (f ^ 2 + (p : 𝕊)))) :=
  not_normal_itin_q₁_of_eq f _ p rfl

/-- Every root of an Artin-Schreier equation `Y² + Y = h` (`h` a polynomial) has a non-normal
itinerary under the shadow of `3`: in characteristic `2` it is `y² + h`. -/
theorem not_normal_itin_q₁_of_artinSchreier (y : 𝕊) (h : Polynomial (ZMod 2))
    (hy : y ^ 2 + y = (h : 𝕊)) : ¬ IsNormalSequence 2 (bits (itin q₁ y)) :=
  not_normal_itin_q₁_of_eq y y h (by linear_combination hy - y ^ 2 * two_eq_zero)

/-- A relational orbit is the functional one: the seed determines the orbit and the itinerary. -/
theorem isOrbitAt_eq_orb {q : 𝕊} (hq : constantCoeff q = 1) {o : ℕ → 𝕊} {b : ℕ → Bool}
    (horb : IsOrbitAt X q 1 o b) (k : ℕ) : o k = orb q (o 0) k ∧ b k = itin q (o 0) k := by
  have hk : ∀ k, o k = orb q (o 0) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [orb_succ, ← ih]
      have h := horb k
      cases hb : b k
      · rw [hb] at h
        simp only [Bool.false_eq_true, if_false] at h
        have h0 : constantCoeff (o k) = 0 := by
          have := congrArg constantCoeff h
          simpa using this.symm
        exact (step_of_even q h0 h).symm
      · rw [hb] at h
        simp only [if_true] at h
        have h0 : constantCoeff (o k) = 1 := by
          have := congrArg constantCoeff h
          simp only [map_mul, constantCoeff_X, zero_mul, map_add, hq, one_mul, map_one] at this
          rcases zmod_two_cases (constantCoeff (o k)) with h1 | h1
          · rw [h1] at this; exact absurd this (by decide)
          · exact h1
        exact (step_of_odd hq h0 h).symm
  refine ⟨hk k, ?_⟩
  have h := horb k
  cases hb : b k
  · rw [hb] at h
    simp only [Bool.false_eq_true, if_false] at h
    have h0 : constantCoeff (o k) = 0 := by
      have := congrArg constantCoeff h
      simpa using this.symm
    rw [itin_false (by rw [← hk k]; exact h0)]
  · rw [hb] at h
    simp only [if_true] at h
    have h0 : constantCoeff (o k) = 1 := by
      have := congrArg constantCoeff h
      simp only [map_mul, constantCoeff_X, zero_mul, map_add, hq, one_mul, map_one] at this
      rcases zmod_two_cases (constantCoeff (o k)) with h1 | h1
      · rw [h1] at this; exact absurd this (by decide)
      · exact h1
    rw [itin_true (by rw [← hk k]; exact h0)]

/-- **`ShadowThreeNeverNormal` on the seeds `f² + p`.**  Every orbit of the shadow of `3x + 1`
whose seed is a square plus a polynomial has a non-normal itinerary. -/
theorem shadowThree_not_normal_of_sq_add {o : ℕ → 𝕊} {b : ℕ → Bool}
    (horb : IsOrbitAt X ((shadow 3 : Polynomial (ZMod 2)) : 𝕊) 1 o b)
    (f : 𝕊) (p : Polynomial (ZMod 2)) (h0 : o 0 = f ^ 2 + (p : 𝕊)) :
    ¬ IsNormalSequence 2 (bits b) := by
  have hq : ((shadow 3 : Polynomial (ZMod 2)) : 𝕊) = q₁ := by
    rw [shadow_three, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, q₁]
  rw [hq] at horb
  have hb : b = itin q₁ (o 0) := funext fun k => (isOrbitAt_eq_orb constantCoeff_q₁ horb k).2
  rw [hb]
  exact not_normal_itin_q₁_of_eq f (o 0) p h0

/-! ## Open nodes -/

/-- **Open node, numerically refuted (the sibling fails everywhere).**  For every `q` with
constant term `1`, every power series algebraic over `𝔽₂[X]` has a non-normal itinerary under
`f ↦ f / X ∣ (q f + 1) / X`.

Now believed false; it was proposed on the evidence of `q ∈ {1 + X, (1 + X)², 1 + X + X²}`
alone).  Against it (`experiments/conjugate_drift/char_two_shadows.py`, word length 8, second
half of 16 000 steps): under the shadows of `11` (`1 + X + X³`), `13`, `25`, `27`, `29`, `31`
all seventeen algebraic seeds tested (seven 2-automatic sequences: Thue-Morse, Rudin-Shapiro,
period-doubling, paperfolding, Baum-Sweet, `∑ X^(2^i)`, `∑ X^(2^i - 1)`; both roots of
`Y² + Y = h` for five polynomials `h`) stay within the range of the pseudo-random control
(worst `z < 6`), while under the shadow of `3` the same seeds reach `z` from `83` to `1057`.  At `q = 1` it is true (Christol: the coefficients of an
algebraic series are automatic), and at `q = 1 + X` it is the open node
`ShadowThreeNeverNormal`. -/
def CharTwoAlgebraicNeverNormal : Prop :=
  ∀ q : Polynomial (ZMod 2), q.coeff 0 = 1 →
    ∀ (o : ℕ → PowerSeries (ZMod 2)) (b : ℕ → Bool),
      IsOrbitAt (X : PowerSeries (ZMod 2)) (q : PowerSeries (ZMod 2)) 1 o b →
      IsAlgebraic (Polynomial (ZMod 2)) (o 0) → ¬ IsNormalSequence 2 (bits b)

/-- **Open node: the carry-free shadow of the shift-conjugate `3x + 1` is never normal.**  Under
`q = 1 + X` (the shadow of `3`) every algebraic power series has a non-normal itinerary.

Proved for the seed `∑ X^(2^i)` (`not_normal_itinF`).  Numerics
(`char_two_shadows.py`, 16 000 steps): each of seventeen algebraic seeds (seven automatic
sequences, ten Artin-Schreier roots) misses between `75` and `240` of the `256` words of length
`8`, with `z` from `83` to `1057`; the pseudo-random control misses none.  The Artin-Schreier
itineraries are runs of lengths `2^m` after a short prefix.  Mechanism suggested, not proved:
`step (1 + X) f = shift f + f(0) · f`, so the orbit is `shift^m (shift + 1)^t f`, a walk through
the space-time diagram of the linear cellular automaton `shift + 1` (Pascal's triangle mod 2)
started from the automatic coefficient sequence of `f`, which is 2-automatic in two variables. -/
def ShadowThreeNeverNormal : Prop :=
  ∀ (o : ℕ → PowerSeries (ZMod 2)) (b : ℕ → Bool),
    IsOrbitAt (X : PowerSeries (ZMod 2)) ((shadow 3 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2))
      1 o b →
    IsAlgebraic (Polynomial (ZMod 2)) (o 0) → ¬ IsNormalSequence 2 (bits b)

/-- **Open node: the sibling dichotomy at the carry-free shadow of `q`.**

What is known, by `q` odd (`experiments/conjugate_drift/char_two_shadows.py`):
* false at `3` and `5` (`not_charTwoDichotomyAt_shadow_three`,
  `not_charTwoDichotomyAt_shadow_five`), and at every `q` whose shadow is the square of a
  polynomial, i.e. whose binary digits sit only in even positions (`not_charTwoDichotomyAt_sq_mul`);
* numerically false at `7, 9, 15, 19, 23`: some non-repeating orbit has a structured itinerary
  (`z ≥ 10` at word length `8`), from an algebraic irrational seed at `7, 9, 19, 23` and from a
  polynomial seed at `15, 19`;
* numerically consistent at `11, 13, 25, 27, 29, 31`: every non-repeating orbit tested, from
  seventeen algebraic irrational seeds, one rational and two polynomial seeds, has word counts
  within the control's range (`z < 6`).

The point of the node: the sibling does
not fail uniformly in `q`.  It fails at the shadows of exactly the multipliers the Collatz problem
is about (`3`, and `5`), through Frobenius and Pascal's triangle mod 2, while some
higher-degree shadows look as the conjecture predicts. -/
def CharTwoShadowDichotomy (q : ℕ) : Prop :=
  CharTwoDichotomyAt (shadow q) 1

end NormalNumbers.ConjugateDrift.CharTwoCollatz
