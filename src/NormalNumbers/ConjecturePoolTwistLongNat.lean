/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistLongRuns

/-!
# Integer twists have no long runs

`ConjecturePoolTwistLongRuns` bounds the long runs of every unit twist by half the triangle, and
reduces Half-Atom to the short runs.  For an *integer* twist `q` (prime to 3) the long runs are
not just bounded: from some row on there are none at all.

* `natTwist_longSites_eq_empty`: given the cited Subspace Theorem
  (`TwistStack.SchlickeweiTwoThree`), for `q` prime to 3 and `δ > 0` there is `N₀` with
  `longSites q N r L = ∅` whenever `N ≥ N₀`, `r ≥ 1`, `L ≥ δN`.
* `ShortRunsVanishAt d`: `ShortRunsVanish` for one twist; `shortRunsVanish_iff`.
* `zoneWeight_nat_iff_shortRunsVanishAt`: for an integer twist, `ZoneWeight` is exactly the
  vanishing of its short runs; `natTwistNoAtom_iff_short`, `zoneWeight_one_iff_short` (the powers
  of two).
* `ShortRunsTransfer` (named Prop, open) and `amplificationConverse_of_shortRunsTransfer`: if the
  short runs of the integer twists control those of every twist, the amplification has a converse.
* `HalfAtomShortRuns` (named Prop, open), its proved integer case `halfAtom_imp_short_nat`, and
  `halfAtom_iff_shortRunsVanish` under it.

## Proof of the emptiness

A long site `(n, j)` has an anchor row `κ ≤ n` where the distance `D = dist3 q j κ` from `q 2^κ`
to the nearest multiple of `3^j` is odd and `3 · 2^L · D ≤ 3^j`.  The integer `q 2^κ` is not the
signed residue `± D` itself: otherwise `dist3 q j n = q 2^n ≥ 2^n ≥ 3^j` at the site, against
`3 dist3 q j n ≤ 3^j`.  Two distinct integers congruent modulo `3^j` differ by at least `3^j`, so
`3^j ≤ q 2^κ + D` and `3^j ≤ 2 q 2^κ`.  So `x_0 = q 2^κ` (row gap `t_0 = κ`, length
`ℓ_0 = min κ (log₂(3^j/q))`) and `x_1 = ± D` (`t_1 = 0`, length `L`) form a stack of two runs in
column `j` (`TwistStack.IsStack`) with `3^j ≤ 2^(ℓ_0 + 1) q`, and `TwistStack.stack_le` gives
`2^(ℓ_0 + L) ≤ C 3^j (q 2^N)^ε`, hence `2^L ≤ 2 C q (q 2^N)^ε`.  With `ε = δ/2` and `L ≥ δN`
this fails for large `N`.  The two runs are the run of the integer itself, before it wraps around
`3^j`, and the run of the site: an integer twist has only one source of long runs, its own
initial segment, and that one lies outside the triangle.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistLongNat

open TwistReset TwistZones TwistAmplify TwistRuns TwistStack TwistLongRuns Filter

/-! ### Long sites depend on the twist only modulo `3^height N` -/

theorem dist3_mod {c H j m : ℕ} (hj : j ≤ H) : dist3 (c % 3^H) j m = dist3 c j m := by
  have h : (c % 3^H * 2^m) % 3^j = (c * 2^m) % 3^j :=
    (Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) (Nat.mod_modEq c _)).mul_right _
  unfold dist3
  rw [h]

theorem anc_mod {c H j n : ℕ} (hj : j ≤ H) : anc (c % 3^H) j n = anc c j n := by
  unfold anc
  rw [dist3_mod hj]

/-- The long sites through row `N` depend on the twist only modulo `3^height N`. -/
theorem longSites_mod (c N r L : ℕ) :
    longSites (c % 3^height N) N r L = longSites c N r L := by
  classical
  unfold longSites
  rw [nearSites_mod]
  apply Finset.filter_congr
  intro p hp
  have hs := nearSites_subset_sites hp
  obtain ⟨-, hnN, -, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
  have hj : p.2 ≤ height N := by
    have h1 : p.2 ≤ height p.1 := Nat.le_log_of_pow_le (by decide) hpow
    exact h1.trans (Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hnN))
  rw [anc_mod hj, dist3_mod hj]

/-! ### The emptiness -/

/-- The arithmetic core: a long site of an integer twist `q` gives `2^L ≤ 2 C q B^ε` with
`B = q 2^N`, where `C` is the constant of `stack_le` for two runs. -/
theorem long_site_bound (hS : SchlickeweiTwoThree) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (q N r L : ℕ), ¬ 3 ∣ q → 1 ≤ r → (longSites q N r L).Nonempty →
      (2:ℝ)^L ≤ 2 * C * q * ((q:ℝ) * 2^N)^ε ∨ (2:ℝ)^L < q := by
  classical
  obtain ⟨C, hC⟩ := stack_le hS 2 hε
  refine ⟨C, ?_⟩
  intro q N r L hq hr hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨n, j⟩ := p
  have hnear := longSites_subset q N r L hp
  obtain ⟨-, -, -, -, hjn⟩ := near_dist hr hnear
  obtain ⟨hκn, hnN, hj, h3N, hDn, hDodd, h3dist, hlong⟩ := long_facts hq hr hp
  simp only at hκn hnN hj h3N hDn hDodd h3dist hlong hjn
  set κ := anc q j n with hκ
  set D := dist3 q j κ with hD
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd (h ▸ dvd_zero 3) hq
    · exact h
  have hD0 : 0 < D := dist3_pos hq hj
  have h2L : 1 ≤ 2^L := Nat.one_le_two_pow
  have h3D : 3 * D ≤ 3^j := by
    calc 3 * D ≤ 3 * 2^L * D := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left D (by positivity))
      _ ≤ 3^j := hlong
  -- the case `3^j < q`: then `2^L < q`
  by_cases hqj : 3^j < q
  · right
    have h1 : 2^L ≤ 2^L * D := Nat.le_mul_of_pos_right _ hD0
    have h2 : 2^L * D < q := by
      calc 2^L * D ≤ 3 * 2^L * D := by
            rw [mul_assoc]
            exact Nat.le_mul_of_pos_left _ (by norm_num)
        _ ≤ 3^j := hlong
        _ < q := hqj
    exact_mod_cast (lt_of_le_of_lt h1 h2)
  left
  push Not at hqj
  -- the integer `q 2^κ` is not its own signed residue
  have hne : (q:ℤ) * 2^κ ≠ sres q j κ := by
    intro heq
    have h1 : (D:ℤ) = q * 2^κ := by
      have h2 := abs_sres q j κ
      rw [← heq, abs_of_nonneg (by positivity)] at h2
      rw [hD]
      exact h2.symm
    have h2 : D = q * 2^κ := by exact_mod_cast h1
    have h3 : dist3 q j n = q * 2^n := by
      rw [hDn, h2, show 2^(n-κ) * (q * 2^κ) = q * (2^(n-κ) * 2^κ) by ring, ← pow_add,
        Nat.sub_add_cancel hκn]
    have h4 : 2^n ≤ q * 2^n := Nat.le_mul_of_pos_left _ hq0
    have h5 : 0 < 3^j := by positivity
    omega
  -- two distinct congruent integers differ by at least `3^j`
  have hcong : (3:ℤ)^j ∣ (q:ℤ) * 2^κ - sres q j κ := (sres_modEq q j κ).symm.dvd
  have hsep : (3:ℤ)^j ≤ |(q:ℤ) * 2^κ - sres q j κ| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hcong)
  have hsum : (3:ℤ)^j ≤ (q:ℤ) * 2^κ + D := by
    have h1 := abs_sub ((q:ℤ) * 2^κ) (sres q j κ)
    rw [abs_sres, abs_of_nonneg (show (0:ℤ) ≤ (q:ℤ) * 2^κ by positivity)] at h1
    rw [hD]
    linarith
  have hsumN : 3^j ≤ q * 2^κ + D := by exact_mod_cast hsum
  have hwrap : 3^j ≤ 2^(κ+1) * q := by
    rw [show 2^(κ+1) * q = 2 * (q * 2^κ) by ring]
    omega
  -- the length of the integer's own run
  set m := Nat.log 2 (3^j / q) with hm
  have hdiv0 : 3^j / q ≠ 0 := (Nat.div_pos hqj hq0).ne'
  have hm1 : 2^m * q ≤ 3^j := by
    have h1 : 2^m ≤ 3^j / q := Nat.pow_log_le_self 2 hdiv0
    calc 2^m * q ≤ 3^j / q * q := Nat.mul_le_mul_right _ h1
      _ ≤ 3^j := Nat.div_mul_le_self _ _
  have hm2 : 3^j < 2^(m+1) * q := by
    have h1 : 3^j / q < 2^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 3^j < (3^j / q + 1) * q := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hq0
    calc 3^j < (3^j / q + 1) * q := h2
      _ ≤ 2^(m+1) * q := Nat.mul_le_mul_right _ h1
  set ℓ₀ := min κ m with hℓ₀
  have hℓ₀len : 2^ℓ₀ * q ≤ 3^j :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))) hm1
  have hℓ₀wrap : 3^j ≤ 2^(ℓ₀+1) * q := by
    rcases le_total κ m with h | h
    · rw [hℓ₀, min_eq_left h]
      exact hwrap
    · rw [hℓ₀, min_eq_right h]
      exact hm2.le
  -- the stack of two runs
  let x : ℕ → ℤ := fun i => if i = 0 then (q:ℤ) * 2^κ else sres q j κ
  let A : ℕ → ℕ := fun i => if i = 0 then q else D
  let t : ℕ → ℕ := fun i => if i = 0 then κ else 0
  let ℓ : ℕ → ℕ := fun i => if i = 0 then ℓ₀ else L
  have hst : IsStack 2 j x A t ℓ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · exact hq0
      · exact hD0
    · intro i hi
      interval_cases i
      · simp only [x, A, t, ite_true]
        rw [abs_of_nonneg (by positivity)]
        ring
      · simp only [x, A, t, one_ne_zero, ite_false, pow_zero, one_mul]
        rw [abs_sres]
    · intro i hi i' hi'
      interval_cases i <;> interval_cases i'
      · simp
      · simp only [x, one_ne_zero, ite_false, ite_true]
        exact hcong
      · simp only [x, one_ne_zero, ite_false, ite_true]
        exact (sres_modEq q j κ).dvd
      · simp
    · intro i hi
      interval_cases i
      · simp only [ℓ, A, ite_true]
        exact hℓ₀len
      · simp only [ℓ, A, one_ne_zero, ite_false]
        calc 2^L * D ≤ 3 * 2^L * D := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left _ (by norm_num)
          _ ≤ 3^j := hlong
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [t, ℓ, zero_add, one_ne_zero, ite_false, ite_true]
      exact min_le_left _ _
  have hB1 : (1:ℝ) ≤ (q:ℝ) * 2^N := by
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
    have h2 : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
    nlinarith
  have hxB : ∀ i < 2, |(x i : ℝ)| ≤ (q:ℝ) * 2^N := by
    intro i hi
    interval_cases i
    · simp only [x, ite_true]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
      exact pow_le_pow_right₀ (by norm_num) (hκn.trans hnN)
    · simp only [x, one_ne_zero, ite_false]
      have h1 : |((sres q j κ : ℤ) : ℝ)| = (D : ℝ) := by
        have h2 := congrArg (Int.cast : ℤ → ℝ) (abs_sres q j κ)
        push_cast at h2
        rw [hD]
        exact h2
      rw [h1]
      have h2 : D ≤ q * 2^N := by
        have h3 : 3^j ≤ q * 2^N := h3N.trans (Nat.le_mul_of_pos_left _ hq0)
        omega
      exact_mod_cast h2
  have hmain := hC j x A t ℓ hst ((q:ℝ) * 2^N) hB1 hxB
  have hsum2 : ∑ i ∈ Finset.range 2, ℓ i = ℓ₀ + L := by
    simp [Finset.sum_range_succ, ℓ]
  rw [hsum2, pow_add] at hmain
  have hwrapR : (3:ℝ)^j ≤ 2^(ℓ₀+1) * q := by exact_mod_cast hℓ₀wrap
  have hBε : 0 ≤ ((q:ℝ) * 2^N)^ε := Real.rpow_nonneg (by positivity) ε
  have hpos : (0:ℝ) < 2^ℓ₀ := by positivity
  -- `2^ℓ₀ 2^L ≤ C 3^j B^ε ≤ C 2^(ℓ₀+1) q B^ε`, cancel `2^ℓ₀`
  by_cases hC0 : C ≤ 0
  · exfalso
    have h1 : C * 3^j * ((q:ℝ) * 2^N)^ε ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hBε
      exact mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
    have h2 : (0:ℝ) < 2^ℓ₀ * 2^L := by positivity
    linarith
  push Not at hC0
  have h1 : (2:ℝ)^ℓ₀ * 2^L ≤ C * (2^(ℓ₀+1) * q) * ((q:ℝ) * 2^N)^ε := by
    calc (2:ℝ)^ℓ₀ * 2^L ≤ C * 3^j * ((q:ℝ) * 2^N)^ε := hmain
      _ ≤ C * (2^(ℓ₀+1) * q) * ((q:ℝ) * 2^N)^ε := by
          apply mul_le_mul_of_nonneg_right _ hBε
          exact mul_le_mul_of_nonneg_left hwrapR hC0.le
  have h2 : C * (2^(ℓ₀+1) * q) * ((q:ℝ) * 2^N)^ε =
      2^ℓ₀ * (2 * C * q * ((q:ℝ) * 2^N)^ε) := by
    rw [pow_succ]
    ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 hpos

/-- **Integer twists have no long runs** (given the cited Subspace Theorem).  For `q` prime to 3
and `δ > 0`, from some row `N₀` on, no near site of the twist `q` at any scale `r ≥ 1` lies on a
run of length `≥ δN`: `longSites q N r L = ∅` for `L ≥ δN`. -/
@[blueprint (title := "Integer twists have no long runs: from some row on, no near site of an integer twist lies on a run of length at least delta N (from the p-adic Subspace Theorem)")]
theorem natTwist_longSites_eq_empty (hS : SchlickeweiTwoThree) {q : ℕ} (hq : ¬ 3 ∣ q) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N r L : ℕ, N₀ ≤ N → 1 ≤ r → δ * N ≤ L → longSites q N r L = ∅ := by
  obtain ⟨C, hC⟩ := long_site_bound hS (ε := δ/2) (by positivity)
  set K : ℝ := max (2 * C * q * (q:ℝ)^(δ/2)) q with hK
  set a : ℝ := (2:ℝ)^(δ/2) with ha
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have hev := (tendsto_pow_atTop_atTop_of_one_lt ha1).eventually_gt_atTop K
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro N r L hN hr hL
  by_contra hne
  have hne' : (longSites q N r L).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have haN := hN₀ N hN
  -- `E = 2^((δ/2) N) = a^N`
  set E : ℝ := (2:ℝ)^((δ/2) * N) with hE
  have hEa : E = a^N := by
    rw [hE, ha]
    exact Real.rpow_mul_natCast (by norm_num) _ _
  have hE0 : 0 < E := by positivity
  have hEK : K < E := by rw [hEa]; exact haN
  -- `2^L ≥ E²`
  have hL2 : E * E ≤ (2:ℝ)^L := by
    have h1 : E * E = (2:ℝ)^(δ * N) := by
      rw [hE, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
  -- `B^(δ/2) = q^(δ/2) E`
  have hBε : ((q:ℝ) * 2^N)^(δ/2) = (q:ℝ)^(δ/2) * E := by
    rw [Real.mul_rpow (Nat.cast_nonneg q) (by positivity), hE]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hq1 : (1:ℝ) ≤ E := by
    have h1 : (1:ℝ) ≤ a^N := one_le_pow₀ ha1.le
    rw [hEa]
    exact h1
  rcases hC q N r L hq hr hne' with h | h
  · rw [hBε] at h
    have h1 : E * E ≤ (2 * C * q * (q:ℝ)^(δ/2)) * E := by
      calc E * E ≤ (2:ℝ)^L := hL2
        _ ≤ 2 * C * q * ((q:ℝ)^(δ/2) * E) := h
        _ = (2 * C * q * (q:ℝ)^(δ/2)) * E := by ring
    have h2 : E ≤ 2 * C * q * (q:ℝ)^(δ/2) := le_of_mul_le_mul_right h1 hE0
    have h3 : 2 * C * q * (q:ℝ)^(δ/2) ≤ K := le_max_left _ _
    linarith
  · have h1 : (q:ℝ) ≤ K := le_max_right _ _
    have h2 : E ≤ E * E := by nlinarith
    linarith

/-! ### For integer twists, `ZoneWeight` is a short-run statement -/

/-- `ShortRunsVanish` for one twist `d`. -/
def ShortRunsVanishAt (d : ℕ → Fin 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop,
      ((nearSites (digitsVal d (height N)) N r \
          longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤
        ε * (sites 2 3 N Set.univ).card

theorem shortRunsVanish_iff :
    ShortRunsVanish ↔ ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ShortRunsVanishAt d := Iff.rfl

/-- Vanishing of all near sites implies vanishing of the short ones (no hypothesis). -/
theorem shortRunsVanishAt_of_zoneWeight {d : ℕ → Fin 3} (h : ZoneWeight d) :
    ShortRunsVanishAt d := by
  intro ε hε
  obtain ⟨r, hr, hev⟩ := h ε hε
  refine ⟨r, hr, 1, one_pos, ?_⟩
  filter_upwards [hev] with N hN
  have h1 : ((nearSites (digitsVal d (height N)) N r \
      longSites (digitsVal d (height N)) N r ⌈1 * (N:ℝ)⌉₊).card : ℝ) ≤
      (nearSites (digitsVal d (height N)) N r).card := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  linarith

/-- **For an integer twist, `ZoneWeight` is exactly the vanishing of its short runs** (given the
cited Subspace Theorem): its long runs are empty from some row on. -/
@[blueprint (title := "For an integer twist, no atom at 0 is exactly the vanishing of its short runs (from the p-adic Subspace Theorem)")]
theorem zoneWeight_nat_iff_shortRunsVanishAt (hS : SchlickeweiTwoThree) {q : ℕ} (hq : ¬ 3 ∣ q) :
    ZoneWeight (natDigits q) ↔ ShortRunsVanishAt (natDigits q) := by
  refine ⟨shortRunsVanishAt_of_zoneWeight, ?_⟩
  intro h ε hε
  obtain ⟨r, hr, δ, hδ, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := natTwist_longSites_eq_empty hS hq hδ
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop N₀] with N hN hNge
  have hlong : longSites (digitsVal (natDigits q) (height N)) N r ⌈δ * (N:ℝ)⌉₊ = ∅ := by
    rw [digitsVal_natDigits, longSites_mod]
    exact hN₀ N r _ hNge hr (Nat.le_ceil _)
  rw [hlong, Finset.sdiff_empty] at hN
  exact hN

/-- `NatTwistNoAtom` is the vanishing of the short runs of every integer twist (given the cited
Subspace Theorem). -/
theorem natTwistNoAtom_iff_short (hS : SchlickeweiTwoThree) :
    NatTwistNoAtom ↔ ∀ q : ℕ, ¬ 3 ∣ q → ShortRunsVanishAt (natDigits q) := by
  constructor
  · intro h q hq
    exact (zoneWeight_nat_iff_shortRunsVanishAt hS hq).mp (h q hq)
  · intro h q hq
    exact (zoneWeight_nat_iff_shortRunsVanishAt hS hq).mpr (h q hq)

/-- The powers of two: no atom at 0 is exactly the vanishing of their short runs (given the cited
Subspace Theorem). -/
theorem zoneWeight_one_iff_short (hS : SchlickeweiTwoThree) :
    ZoneWeight (natDigits 1) ↔ ShortRunsVanishAt (natDigits 1) :=
  zoneWeight_nat_iff_shortRunsVanishAt hS (by norm_num)

/-! ### The converse question: from the integer twists to every twist -/

/-- **Short-run transfer** (named Prop, open; not asserted): if the short runs of every integer
twist vanish, so do those of every unit twist.  The converse direction is free
(`shortRunsVanishAt_nat_of_shortRunsVanish`), so under it the two statements are equivalent.

Mechanism: none known.  The amplification, which carries an integer atom to every twist, has no
analogue here: a reset to a residue `≥ 3^M` has its zero zone only above column `M`, so a twist
with large residues gets no zone to copy below.  The integer case is believed (it is
`NatTwistNoAtom`, given the cited theorem), so the Prop is as plausible as
`ShortRunsVanish` itself. -/
def ShortRunsTransfer : Prop :=
  (∀ q : ℕ, ¬ 3 ∣ q → ShortRunsVanishAt (natDigits q)) → ShortRunsVanish

/-- The integer twists are unit twists: `ShortRunsVanish` contains its integer case. -/
theorem shortRunsVanishAt_nat_of_shortRunsVanish (h : ShortRunsVanish) {q : ℕ} (hq : ¬ 3 ∣ q) :
    ShortRunsVanishAt (natDigits q) := by
  apply h
  intro h0
  apply hq
  have h1 : (natDigits q 0 : ℕ) = q % 3 := by simp [natDigits]
  rw [h0] at h1
  exact Nat.dvd_of_mod_eq_zero (by simpa using h1.symm)

/-- **Question (e) reduced to the short runs**: the short-run transfer gives the converse of the
amplification, `NatTwistNoAtom → HalfAtom` (given the cited Subspace Theorem).  So, modulo the
cited theorem and `ShortRunsTransfer`, Half-Atom, `NatTwistNoAtom` and the pool's
`NoRationalConcentration` are one statement. -/
@[blueprint (title := "The converse of the amplification follows from the transfer of short runs from integer twists to all twists (from the p-adic Subspace Theorem)")]
theorem amplificationConverse_of_shortRunsTransfer (hS : SchlickeweiTwoThree)
    (h : ShortRunsTransfer) : AmplificationConverse := by
  intro hN
  exact halfAtom_of_shortRunsVanish hS (h ((natTwistNoAtom_iff_short hS).mp hN))

/-- **Half-Atom forces the short runs to vanish?** (named Prop, open; not asserted.)  The other
converse: given the cited theorem, `ShortRunsVanish → HalfAtom` is proved
(`halfAtom_of_shortRunsVanish`), and this Prop is the reverse arrow.  Mechanism: none known.  The
amplification proves its integer case (`halfAtom_imp_short_nat`); for a twist with large residues
there is no zero zone to copy its short runs under, and the history of a reset is forced (the
backward orbit of the target, `TwistHistory.nearSites_eq_backSites`), so a short-run atom of a
general twist cannot be placed under a long run.  It holds if `ShortRunsVanish`
does. -/
def HalfAtomShortRuns : Prop := HalfAtom → ShortRunsVanish

/-- The integer case of `HalfAtomShortRuns` is proved (given the cited theorem): Half-Atom gives
`NatTwistNoAtom` by the amplification, hence the vanishing of the short runs of every integer
twist. -/
theorem halfAtom_imp_short_nat (hS : SchlickeweiTwoThree) (h : HalfAtom) {q : ℕ} (hq : ¬ 3 ∣ q) :
    ShortRunsVanishAt (natDigits q) :=
  (natTwistNoAtom_iff_short hS).mp (natTwistNoAtom_of_halfAtom h) q hq

/-- Under `HalfAtomShortRuns`, Half-Atom is exactly the vanishing of the short runs (given the cited
theorem). -/
theorem halfAtom_iff_shortRunsVanish (hS : SchlickeweiTwoThree) (h : HalfAtomShortRuns) :
    HalfAtom ↔ ShortRunsVanish :=
  ⟨h, halfAtom_of_shortRunsVanish hS⟩

end NormalNumbers.ConjecturePoolDigits.TwistLongNat
