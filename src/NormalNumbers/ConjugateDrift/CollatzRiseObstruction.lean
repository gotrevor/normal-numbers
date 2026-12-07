/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzRisePrefix
import NormalNumbers.ConjugateDrift.CharTwoCollatz
import NormalNumbers.ConjugateDrift.CollatzContracting

/-!
# The positive rise algebraicity premise conflicts with the dichotomy

The `01` indicator has no adjacent ones. For a normal input it is not eventually
periodic: a period `p` would exclude the input word `0^(p+1)1`. Consequently its
realizing orbit is injective but its itinerary is not normal. The dichotomy
therefore makes this transformed seed transcendental.

This tests the pointwise premise itself, rather than another uniform formula.
The incompatibility is conditional on the dichotomy; neither conjecture is
decided unconditionally.
-/

namespace NormalNumbers.ConjugateDrift.CollatzRiseObstruction

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzFiniteState
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier
open NormalNumbers.ConjugateDrift.CollatzRisePrefix
open NormalNumbers.ConjugateDrift.CollatzContracting

theorem rise_no_adjacent (b : ℕ → Bool) (n : ℕ) :
    ¬ (rise b n = true ∧ rise b (n + 1) = true) := by
  simp only [rise_eq_true_iff]
  rintro ⟨⟨_, h⟩, ⟨h', _⟩⟩
  simp [h] at h'

@[blueprint (title := "The positive rise itinerary is never normal")]
theorem not_normal_rise (b : ℕ → Bool) : ¬ IsNormalSequence 2 (bits (rise b)) := by
  apply CharTwoCollatz.not_normal_of_no_match_from (bits (rise b)) [1, 1]
    (by decide) (by simp) 0
  intro i _ hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  simp only [bits, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  exact rise_no_adjacent b i ⟨by simpa using h0, by simpa using h1⟩

/-- A proposed period of the indicator excludes an explicit binary input word. -/
theorem no_zero_run_one_of_rise_period (b : ℕ → Bool) (m p : ℕ) (hp : 0 < p)
    (hper : ∀ k ≥ m, rise b (k + p) = rise b k) (i : ℕ) (hi : m ≤ i)
    (hz : ∀ j ≤ p, b (i + j) = false) (ho : b (i + (p + 1)) = true) : False := by
  have h0 : rise b i = false := by
    simp [rise, hz 1 hp]
  have h1 : rise b (i + p) = true :=
    (rise_eq_true_iff b (i + p)).2 ⟨hz p le_rfl, by simpa [Nat.add_assoc] using ho⟩
  rw [hper i hi, h0] at h1
  contradiction

@[blueprint (title := "Normal input itineraries have aperiodic rise indicators")]
theorem rise_not_eventually_periodic (b : ℕ → Bool) (hn : IsNormalSequence 2 (bits b)) :
    ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, rise b (k + p) = rise b k := by
  rintro ⟨m, p, hp, hper⟩
  let w : List ℕ := List.ofFn (fun j : Fin (p + 2) => if j.val = p + 1 then 1 else 0)
  have hw : w ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [w] at this
  have hwd : ∀ d ∈ w, d < 2 := by
    intro d hd
    simp only [w, List.mem_ofFn] at hd
    obtain ⟨j, rfl⟩ := hd
    split_ifs <;> norm_num
  apply CharTwoCollatz.not_normal_of_no_match_from (bits b) w hw hwd m ?_ hn
  intro i hi hm
  have hwlen : w.length = p + 2 := List.length_ofFn
  have hmatch (j : ℕ) (hj : j < p + 2) :
      (b (i + j)).toNat = if j = p + 1 then 1 else 0 := by
    have hjw : j < w.length := by rw [hwlen]; exact hj
    have hh := hm j hjw
    rw [List.getD_eq_getElem _ _ hjw] at hh
    simpa only [w, bits, List.getElem_ofFn] using hh
  apply no_zero_run_one_of_rise_period b m p hp hper i hi
  · intro j hj
    have hh := hmatch j (by omega)
    simpa [show j ≠ p + 1 by omega] using hh
  · simpa using hmatch (p + 1) (by omega)

/-- The deterministic orbit recurrence converts a repeated state into a period
of its itinerary, for any multiplier. -/
theorem injective_of_aperiodic_q (q : ℤ_[2]) (r : ℕ → ℤ_[2]) (c : ℕ → Bool)
    (hr : IsOrbit q 1 r c)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, c (k + p) = c k) : Injective r := by
  intro i j hij
  by_contra hne
  have main (i j : ℕ) (hij' : r i = r j) (hlt : i < j) : False := by
    apply hap
    refine ⟨i, j - i, by omega, ?_⟩
    intro k hk
    have hh := (orbit_unique 1 (by decide) (isOrbit_tail hr i) (isOrbit_tail hr j)
      hij' (k - i)).2
    convert hh.symm using 1 <;> congr 1 <;> omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact main i j hij hlt
  · exact main j i hij.symm hlt

theorem injective_rise_of_normal (q : ℤ_[2]) (b : ℕ → Bool)
    (hn : IsNormalSequence 2 (bits b)) (r : ℕ → ℤ_[2])
    (hr : IsOrbit q 1 r (rise b)) : Injective r :=
  injective_of_aperiodic_q q r (rise b) hr (rise_not_eventually_periodic b hn)

@[blueprint (title := "The dichotomy makes the rise seed of every normal itinerary transcendental")]
theorem not_isAlgebraic_rise_of_dichotomy (q : ℕ) (hd : AlgebraicDichotomy q)
    (b : ℕ → Bool) (hn : IsNormalSequence 2 (bits b)) (r : ℕ → ℤ_[2])
    (hr : IsOrbit (q : ℤ_[2]) 1 r (rise b)) : ¬ IsAlgebraic ℤ (r 0) := by
  intro ha
  rcases hd r (rise b) hr ha with hni | hnormal
  · exact hni (injective_rise_of_normal _ b hn r hr)
  · exact not_normal_rise b hnormal

@[blueprint (title := "Positive rise algebraicity is incompatible with the algebraic dichotomy")]
theorem not_injectiveRiseAlgebraicity_of_dichotomy (q : ℕ) (hq : Odd q)
    (hd : AlgebraicDichotomy q) : ¬ InjectiveRiseAlgebraicity q := by
  intro hA
  obtain ⟨b, ha, hi⟩ := exists_algebraic_injective_itinerary q hq
  have hn := (hd (CollatzRisePrefix.orbit q hq b) b
    (orbit_spec q hq b) ha).resolve_left (not_not.mpr hi)
  obtain ⟨r, hr, hra⟩ := hA (CollatzRisePrefix.orbit q hq b) b (orbit_spec q hq b) hi ha
  exact not_isAlgebraic_rise_of_dichotomy q hd b hn r hr hra

/-- Every pair of rise bits has at most one odd step, so its real multiplier
for `3x+1` is at most `3/4`. -/
theorem blocky_rise (b : ℕ → Bool) (k : ℕ) :
    Blocky 2 ((List.range (2 * k)).map (rise b)) := by
  induction k with
  | zero => exact Blocky.nil
  | succ k ih =>
    have he : (List.range (2 * (k + 1))).map (rise b) =
        (List.range (2 * k)).map (rise b) ++ [rise b (2 * k), rise b (2 * k + 1)] := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ]
      simp
    rw [he]
    refine ih.append (Blocky.single _ (by simp) ?_)
    have hn := rise_no_adjacent b (2 * k)
    cases h0 : rise b (2 * k) <;> cases h1 : rise b (2 * k + 1) <;> simp_all

theorem blockCover_rise (b : ℕ → Bool) : BlockCover (rise b) 2 := fun k =>
  ⟨(List.range (2 * k)).map (rise b), blocky_rise b k, by simp; omega, fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; simp⟩

@[blueprint (title := "The 3x+1 rise seed of a normal itinerary is irrational unconditionally")]
theorem not_isRat_rise_of_normal (b : ℕ → Bool) (hn : IsNormalSequence 2 (bits b))
    (r : ℕ → ℤ_[2]) (hr : IsOrbit (3 : ℤ_[2]) 1 r (rise b)) :
    ¬ CollatzRational.IsRat (r 0) :=
  not_isRat_of_blockCover r (rise b) hr 2 (blockCover_rise b)
    (rise_not_eventually_periodic b hn)

/-- The rational periodicity conjecture is unnecessary: rise itineraries have
contracting two-step blocks, so their rational case is already a theorem. -/
@[blueprint (title := "The irrational Collatz-Borel half forces normal inputs' rise seeds transcendental")]
theorem not_isAlgebraic_rise_of_irrationalCase (hI : CollatzRational.IrrationalCollatzBorel)
    (b : ℕ → Bool) (hn : IsNormalSequence 2 (bits b)) (r : ℕ → ℤ_[2])
    (hr : IsOrbit (3 : ℤ_[2]) 1 r (rise b)) : ¬ IsAlgebraic ℤ (r 0) := by
  intro ha
  exact not_normal_rise b
    (hI r (rise b) hr ha (not_isRat_rise_of_normal b hn r hr))

@[blueprint (title := "Positive rise algebraicity contradicts even the irrational half of Collatz-Borel")]
theorem not_injectiveRiseAlgebraicity_of_irrationalCase
    (hI : CollatzRational.IrrationalCollatzBorel) : ¬ InjectiveRiseAlgebraicity 3 := by
  intro hA
  obtain ⟨s, hs⟩ := exists_sqrt_seventeen
  obtain ⟨o, b, h0, ho⟩ := exists_orbit 3 1 (by decide) (by decide) s
  have ho' : IsOrbit (3 : ℤ_[2]) 1 o b := by simpa using ho
  have hs' : o 0 ^ 2 = 17 := by rw [h0]; exact hs
  have hirr := CollatzRational.not_isRat_of_sq_eq_seventeen hs'
  have ha : IsAlgebraic ℤ (o 0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 17,
      Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hs']
    simp
  have hi : Injective o := by
    by_contra hni
    exact hirr (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b ho hni)
  obtain ⟨r, hr, hra⟩ := hA o b ho' hi ha
  exact not_isAlgebraic_rise_of_irrationalCase hI b (hI o b ho' ha hirr) r hr hra

/-- A second rise transform introduces no new recurrence: it is just the tail
of the first indicator. -/
theorem rise_rise (b : ℕ → Bool) : rise (rise b) = fun n => rise b (n + 1) := by
  funext n
  have hn := rise_no_adjacent b n
  cases h0 : rise b n <;> cases h1 : rise b (n + 1) <;> simp_all [rise]

theorem seed_rise_rise (q : ℕ) (hq : Odd q) (b : ℕ → Bool) :
    seed q hq (rise (rise b)) = CollatzRisePrefix.orbit q hq (rise b) 1 := by
  rw [rise_rise]
  exact seed_eq q hq _ (fun n => CollatzRisePrefix.orbit q hq (rise b) (1 + n))
    (by simpa [Nat.add_comm] using isOrbit_tail (orbit_spec q hq (rise b)) 1)

/-- The same incompatibility is already present in the binary-shift member. -/
theorem not_injectiveRiseAlgebraicity_one_of_twoAdicBorel
    (hB : CollatzFamily.TwoAdicBorel) : ¬ InjectiveRiseAlgebraicity 1 :=
  not_injectiveRiseAlgebraicity_of_dichotomy 1 odd_one
    (CollatzUnits.algebraicDichotomy_one_iff.mpr hB)

/-- Known-answer control: the periodic `1,0` itinerary has seed 1 and its rise
indicator has seed 2. Nonnormality alone does not force transcendence. -/
theorem periodic_rise_seed_control :
    seed 3 (by decide) (fun n => decide (n % 2 = 0)) = 1 ∧
      seed 3 (by decide) (rise (fun n => decide (n % 2 = 0))) = 2 := by
  have ho : IsOrbit (3 : ℤ_[2]) 1
      (fun n => if n % 2 = 0 then 1 else 2) (fun n => decide (n % 2 = 0)) := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      norm_num [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  constructor
  · simpa using seed_eq 3 (by decide) _ _ ho
  · have he : rise (fun n => decide (n % 2 = 0)) =
        fun n => decide ((1 + n) % 2 = 0) := by
      funext n
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        simp [rise, h, h', Nat.add_comm 1 n]
      · have h' : (n + 1) % 2 = 0 := by omega
        simp [rise, h, h', Nat.add_comm 1 n]
    rw [he]
    simpa using seed_eq 3 (by decide) _ _ (isOrbit_tail ho 1)

end NormalNumbers.ConjugateDrift.CollatzRiseObstruction
