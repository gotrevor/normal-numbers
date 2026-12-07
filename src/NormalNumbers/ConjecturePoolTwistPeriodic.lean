/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistZones
import NormalNumbers.ConjecturePoolTwistLongRuns
import Architect

/-!
# Periodic stacks of runs: the valuation principle

The crux of the twist lane (`TwistZones.HalfAtom`, `TwistLongRuns.ShortRunsVanish`,
`TwistDualReset.ColumnBudget`) is a bound for columns that hold unboundedly many runs.  The known
false sibling (`ConjecturePoolTwistCharThree`) fails through one shape of stack: column `3^s - 1` of
`(1 + X)^n` over `ZMod 3` holds a run of maximal length every `3^s` rows (`cdigit_col_eq_zero`), a
*periodic* stack whose period is a power of the Frobenius.  This file proves that the integers do
not allow that shape, for every unit twist, with no hypothesis.

* `valuation_principle`: **the mechanism.**  Let `e` be integer weights on a finite set of rows.
  If `3^ν` divides `Σ e_i 2^(n_i)` and `3^J` does not divide `c Σ e_i 2^(n_i)`, then
  `3^ν ≤ Σ |e_i| dist_i`, where `dist_i` is the distance of `c 2^(n_i)` to `0` modulo `3^J`.
  (The combination of the signed residues is a nonzero multiple of `3^ν`.)  So the rows of the
  support cannot all be deeper than `J - ν + log₃ ‖e‖₁` in column `J`.
* `ap_stack`: the weights of `(X^D - 1)^l`.  If `3^v` exactly divides `2^D - 1` and `v l < J`,
  then among the `l + 1` rows `n₀, n₀ + D, …, n₀ + l D` of column `J` one has
  `dist ≥ (3^v / 2)^l`.  `three_pow_dvd_period`, `not_three_pow_succ_dvd_period`: `D = 2·3^(v-1)`.
* `periodic_stack_not_near`: in near-site terms, for `2^l 3^J < 3^(v l + r)`.
* `card_not_near_block`: **the density form.**  In column `J`, any `q (l+1) D` consecutive rows
  hold at least `q D` sites that are not near: a share `1/(l+1)` of every such block of rows.
* `hyp_strip`: the reach.  The hypotheses force `J < v l + r` and `2^l < 3^r`.
* `circDist_zero_twist`: the control.  For the non-unit twist `0` every distance is `0`.
* `circDist_eq_dist3`: the distance is `TwistLongRuns.dist3`.

## What it reaches, and what it does not

With `l = ⌊(J-1)/v⌋` the depth bound is `J - l (v - log₃ 2) ≈ 0.63 J / v + v`: a column `J` cannot
hold `⌈J/v⌉` runs deeper than that at rows in progression with difference `2·3^(v-1)`.  The number
of runs is unbounded (`J / v`), the twist is arbitrary, and the three controls of the Maze row
"Half-Atom middle range" behave as required: every unit twist satisfies it (the exact resets
included), the twist `0` does not (`circDist_zero_twist`), and the sibling in characteristic 3 does
not (the step `|Σ e_i s_i| ≤ ‖e‖₁ max |s_i|` against `3^ν ≤ |Σ e_i s_i|` is archimedean).

It is **not** a mechanism for the crux.  The method is linear in the residues: a relation `e`
certifies a site of column `J` that is not near at scale `r` only if `J - r < ν - log₃ ‖e‖₁` and
`ν < J`.  For the weights of `(X^D - 1)^l` that is `J < v l + r` with `2^l < 3^r` (`hyp_strip`),
and `D = 2·3^(v-1) ≤ N` caps `v` at `log₃ N`: at a fixed scale the theorem lives in the strip
`J < r (1.585 log₃ N + 1)`, of vanishing share, and counts order `N log N` sites that are not
near, as the bottom strip does (`TwistBlocks.brokenSites_one_ge_log`).  Beyond progressions, a
relation with bounded `‖e‖₁` and valuation `ν` close to `J ≍ N` on rows `≤ N` is a multiple of
`3^ν` with a bounded number of signed binary digits; a count of such integers suggests
`ν = O(log N)` (a heuristic, not a theorem).  Forms of degree `d` in the residues need depth above
`J (1 - 1/d)`.  Paper only (lap 18): supports with holes (`Q(θ)(1 - z)^L` in place of
`(1 - z)^l`) lose a factor `L^H` for `H` holes, and arbitrary supports through Siegel's lemma
reduce to the pigeonhole budget.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistPeriodic

open TwistReset TwistZones

/-- The distance of `x` to `0` on the circle `ℤ / M`. -/
def circDist (x M : ℕ) : ℕ := min (x % M) (M - x % M)

/-- `circDist` is the lane's `dist3` (`TwistLongRuns`), the distance from `c 2^n` to the nearest
multiple of `3^j`. -/
theorem circDist_eq_dist3 (c j n : ℕ) :
    circDist (c * 2 ^ n) (3 ^ j) = TwistLongRuns.dist3 c j n := rfl

/-- A signed representative of `x` modulo `M` of absolute value `circDist x M`. -/
private theorem exists_signed (x M : ℕ) (hM : 0 < M) :
    ∃ s : ℤ, (M : ℤ) ∣ (x : ℤ) - s ∧ |s| = (circDist x M : ℤ) := by
  have hlt : x % M < M := Nat.mod_lt _ hM
  have hx : (x : ℤ) = (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod x M).symm
  by_cases h : x % M ≤ M - x % M
  · refine ⟨((x % M : ℕ) : ℤ), ⟨((x / M : ℕ) : ℤ), by rw [hx]; ring⟩, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    unfold circDist
    rw [min_eq_left h]
  · refine ⟨((x % M : ℕ) : ℤ) - (M : ℤ), ⟨((x / M : ℕ) : ℤ) + 1, by rw [hx]; ring⟩, ?_⟩
    have hle : M - x % M ≤ x % M := by omega
    unfold circDist
    rw [min_eq_right hle, abs_of_nonpos (by
      have : ((x % M : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast hlt
      linarith), Nat.cast_sub hlt.le]
    ring

/-- **The valuation principle.**  If a combination `Σ e_i 2^(n_i)` of powers of two is divisible
by `3^ν`, and its product with the twist `c` is not divisible by `3^J`, then the residues of
`c 2^(n_i)` modulo `3^J` cannot all be small: `3^ν ≤ Σ |e_i| dist_i`. -/
@[blueprint (title := "Valuation principle: a 3-divisible combination of powers of two bounds the residues of every unit twist from below")]
theorem valuation_principle {ι : Type*} (s : Finset ι) (c J ν : ℕ) (n : ι → ℕ) (e : ι → ℤ)
    (hdvd : (3 : ℤ) ^ ν ∣ ∑ i ∈ s, e i * 2 ^ (n i))
    (hnd : ¬ (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ i ∈ s, e i * 2 ^ (n i)) :
    (3 : ℤ) ^ ν ≤ ∑ i ∈ s, |e i| * (circDist (c * 2 ^ (n i)) (3 ^ J) : ℤ) := by
  have hνJ : ν ≤ J := by
    by_contra h
    exact hnd (((pow_dvd_pow 3 (not_le.mp h).le).trans hdvd).mul_left _)
  choose σ hσ₁ hσ₂ using fun i => exists_signed (c * 2 ^ (n i)) (3 ^ J) (by positivity)
  have hJ : (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ i ∈ s, e i * 2 ^ (n i) - ∑ i ∈ s, e i * σ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h := hσ₁ i
    push_cast at h
    have e1 : (c : ℤ) * (e i * 2 ^ (n i)) - e i * σ i = e i * ((c : ℤ) * 2 ^ (n i) - σ i) := by ring
    rw [e1]
    exact h.mul_left _
  have hT : (3 : ℤ) ^ ν ∣ ∑ i ∈ s, e i * σ i := by
    have h1 : (3 : ℤ) ^ ν ∣ (c : ℤ) * ∑ i ∈ s, e i * 2 ^ (n i) := hdvd.mul_left _
    have h2 : (3 : ℤ) ^ ν ∣ (c : ℤ) * ∑ i ∈ s, e i * 2 ^ (n i) - ∑ i ∈ s, e i * σ i :=
      (pow_dvd_pow 3 hνJ).trans hJ
    have h3 := dvd_sub h1 h2
    simpa using h3
  have hne : ∑ i ∈ s, e i * σ i ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at hJ
    exact hnd hJ
  have hle : (3 : ℤ) ^ ν ≤ |∑ i ∈ s, e i * σ i| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hT)
  calc (3 : ℤ) ^ ν ≤ |∑ i ∈ s, e i * σ i| := hle
    _ ≤ ∑ i ∈ s, |e i * σ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |e i| * (circDist (c * 2 ^ (n i)) (3 ^ J) : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, hσ₂ i]

/-- **Periodic stacks are shallow.**  Let `3^v` exactly divide `2^D - 1` and `v l < J`.  For every
unit twist `c` and every row `n₀`, one of the `l + 1` rows `n₀ + k D`, `k ≤ l`, has distance at
least `(3^v / 2)^l` to `0` in column `J`. -/
@[blueprint (title := "A column cannot hold l+1 deep sites in a progression of rows of difference D when 3^v exactly divides 2^D - 1")]
theorem ap_stack {c J v D l : ℕ} (hc : ¬ 3 ∣ c) (hD : 3 ^ v ∣ 2 ^ D - 1)
    (hD' : ¬ 3 ^ (v + 1) ∣ 2 ^ D - 1) (hl : v * l < J) (n₀ : ℕ) :
    ∃ k, k ≤ l ∧ 3 ^ (v * l) ≤ 2 ^ l * circDist (c * 2 ^ (n₀ + k * D)) (3 ^ J) := by
  classical
  obtain ⟨u, hu⟩ := hD
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨w, rfl⟩
    exact hD' ⟨w, by rw [hu, pow_succ]; ring⟩
  have h2 : (2 : ℤ) ^ D - 1 = 3 ^ v * (u : ℤ) := by
    have h1 : ((2 ^ D - 1 : ℕ) : ℤ) = (2 : ℤ) ^ D - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    rw [← h1, hu]
    push_cast
    ring
  -- the weights of `(X^D - 1)^l`
  have hid : ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * 2 ^ (n₀ + m * D) =
        2 ^ n₀ * ((3 : ℤ) ^ v * (u : ℤ)) ^ l := by
    rw [← h2, sub_eq_add_neg, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_add, pow_mul']
    ring
  have hdvd : (3 : ℤ) ^ (v * l) ∣ ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * 2 ^ (n₀ + m * D) := by
    rw [hid, mul_pow, ← pow_mul]
    exact ⟨2 ^ n₀ * (u : ℤ) ^ l, by ring⟩
  have hnd : ¬ (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * 2 ^ (n₀ + m * D) := by
    rw [hid]
    intro h
    have hnat : (3 : ℕ) ^ J ∣ 3 ^ (v * l) * (c * 2 ^ n₀ * u ^ l) := by
      have e1 : (c : ℤ) * (2 ^ n₀ * ((3 : ℤ) ^ v * (u : ℤ)) ^ l) =
          ((3 ^ (v * l) * (c * 2 ^ n₀ * u ^ l) : ℕ) : ℤ) := by
        push_cast
        rw [mul_pow, ← pow_mul]
        ring
      rw [e1] at h
      exact_mod_cast h
    obtain ⟨t, ht⟩ : ∃ t, J = v * l + (t + 1) := ⟨J - v * l - 1, by omega⟩
    rw [ht, pow_add] at hnat
    have h3 : 3 ^ (t + 1) ∣ c * 2 ^ n₀ * u ^ l :=
      (Nat.mul_dvd_mul_iff_left (by positivity)).mp hnat
    have h4 : 3 ∣ c * 2 ^ n₀ * u ^ l := (dvd_pow_self 3 (by omega)).trans h3
    have hp : Nat.Prime 3 := by norm_num
    rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
    · rcases (Nat.Prime.dvd_mul hp).mp h5 with h6 | h6
      · exact hc h6
      · have := Nat.Prime.dvd_of_dvd_pow hp h6
        omega
    · exact hu3 (Nat.Prime.dvd_of_dvd_pow hp h5)
  have hmain := valuation_principle (Finset.range (l + 1)) c J (v * l)
    (fun m => n₀ + m * D) (fun m => (-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) hdvd hnd
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (l + 1))
    (fun m => circDist (c * 2 ^ (n₀ + m * D)) (3 ^ J)) ⟨0, by simp⟩
  refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, ?_⟩
  have hsum : ∑ m ∈ Finset.range (l + 1),
      |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| * (circDist (c * 2 ^ (n₀ + m * D)) (3 ^ J) : ℤ) ≤
        ((2 ^ l * circDist (c * 2 ^ (n₀ + k * D)) (3 ^ J) : ℕ) : ℤ) := by
    have habs : ∀ m, |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| = (l.choose m : ℤ) := by
      intro m
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    calc ∑ m ∈ Finset.range (l + 1),
          |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| * (circDist (c * 2 ^ (n₀ + m * D)) (3 ^ J) : ℤ)
        ≤ ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℤ) * (circDist (c * 2 ^ (n₀ + k * D)) (3 ^ J) : ℤ) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [habs m]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hmax m hm
      _ = ((2 ^ l * circDist (c * 2 ^ (n₀ + k * D)) (3 ^ J) : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hch : ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) = 2 ^ l := by
            exact_mod_cast Nat.sum_range_choose l
          rw [hch]
          push_cast
          ring
  have hfin : ((3 ^ (v * l) : ℕ) : ℤ) ≤
      ((2 ^ l * circDist (c * 2 ^ (n₀ + k * D)) (3 ^ J) : ℕ) : ℤ) := by
    push_cast
    push_cast at hsum
    exact hmain.trans hsum
  exact_mod_cast hfin

/-- `3^v` divides `2^(2·3^(v-1)) - 1` (Euler). -/
theorem three_pow_dvd_period {v : ℕ} (hv : 1 ≤ v) : 3 ^ v ∣ 2 ^ (2 * 3 ^ (v - 1)) - 1 := by
  have hφ : Nat.totient (3 ^ v) = 2 * 3 ^ (v - 1) := by
    rw [Nat.totient_prime_pow (by norm_num) (by omega)]
    ring
  have h := Nat.ModEq.pow_totient (Nat.Coprime.pow_right v (by norm_num : Nat.Coprime 2 3))
  rw [hφ] at h
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm

/-- `3^(v+1)` does not divide `2^(2·3^(v-1)) - 1` (lifting the exponent). -/
theorem not_three_pow_succ_dvd_period {v : ℕ} (hv : 1 ≤ v) :
    ¬ 3 ^ (v + 1) ∣ 2 ^ (2 * 3 ^ (v - 1)) - 1 := by
  intro h
  have hpos : 1 ≤ 2 * 3 ^ (v - 1) := by
    have : 0 < 3 ^ (v - 1) := by positivity
    omega
  have h1 := three_pow_dvd_two_pow_sub_one_le hpos h
  have hlt : 2 * 3 ^ (v - 1) < 3 ^ v := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have : 0 < 3 ^ w := by positivity
    omega
  have h2 : Nat.log 3 (2 * 3 ^ (v - 1)) < v := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- A site whose residue is farther than `3^(j-r)` from `0` is not a near site. -/
theorem not_near_of_circDist {c N r n j : ℕ}
    (h : 3 ^ j < 3 ^ r * circDist (c * 2 ^ n) (3 ^ j)) : (n, j) ∉ nearSites c N r := by
  intro hp
  simp only [nearSites, nearZero, nearOne, Finset.mem_union, Finset.mem_filter] at hp
  unfold circDist at h
  rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
  · have h1 : 3 ^ r * min (c * 2 ^ n % 3 ^ j) (3 ^ j - c * 2 ^ n % 3 ^ j) ≤
        3 ^ r * (c * 2 ^ n % 3 ^ j) := Nat.mul_le_mul_left _ (min_le_left _ _)
    omega
  · have h1 : 3 ^ r * min (c * 2 ^ n % 3 ^ j) (3 ^ j - c * 2 ^ n % 3 ^ j) ≤
        3 ^ r * (3 ^ j - c * 2 ^ n % 3 ^ j) := Nat.mul_le_mul_left _ (min_le_right _ _)
    omega

/-- **Periodic stacks, in near-site terms.**  For a unit twist, `v ≥ 1`, `v l < J` and
`2^l 3^J < 3^(v l + r)`, one of the rows `n₀ + k·2·3^(v-1)`, `k ≤ l`, is not a near site of
column `J` at scale `r`. -/
@[blueprint (title := "Among l+1 rows of column J in progression of difference 2·3^(v-1), one is not near")]
theorem periodic_stack_not_near {c J v l r : ℕ} (hc : ¬ 3 ∣ c) (hv : 1 ≤ v) (hl : v * l < J)
    (hr : 2 ^ l * 3 ^ J < 3 ^ (v * l + r)) (n₀ N : ℕ) :
    ∃ k, k ≤ l ∧ (n₀ + k * (2 * 3 ^ (v - 1)), J) ∉ nearSites c N r := by
  obtain ⟨k, hk, hle⟩ := ap_stack hc (three_pow_dvd_period hv) (not_three_pow_succ_dvd_period hv)
    hl n₀
  refine ⟨k, hk, not_near_of_circDist ?_⟩
  have h1 : 2 ^ l * 3 ^ J <
      2 ^ l * (3 ^ r * circDist (c * 2 ^ (n₀ + k * (2 * 3 ^ (v - 1)))) (3 ^ J)) := by
    calc 2 ^ l * 3 ^ J < 3 ^ (v * l + r) := hr
      _ = 3 ^ r * 3 ^ (v * l) := by rw [pow_add]; ring
      _ ≤ 3 ^ r * (2 ^ l * circDist (c * 2 ^ (n₀ + k * (2 * 3 ^ (v - 1)))) (3 ^ J)) :=
          Nat.mul_le_mul_left _ hle
      _ = 2 ^ l * (3 ^ r * circDist (c * 2 ^ (n₀ + k * (2 * 3 ^ (v - 1)))) (3 ^ J)) := by ring
  exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)

/-- **The reach of `periodic_stack_not_near`.**  Its two hypotheses force `J < v l + r` and
`2^l < 3^r`, so `J < r (1.585 v + 1)`: with `2·3^(v-1) ≤ N` the theorem speaks about a strip of
`O(r log N)` columns only. -/
theorem hyp_strip {J v l r : ℕ} (hl : v * l < J) (hr : 2 ^ l * 3 ^ J < 3 ^ (v * l + r)) :
    J < v * l + r ∧ 2 ^ l < 3 ^ r := by
  constructor
  · by_contra h
    have h1 : 3 ^ (v * l + r) ≤ 3 ^ J := Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)
    have h2 : 3 ^ J ≤ 2 ^ l * 3 ^ J := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · have h1 : 3 ^ (v * l + r) ≤ 3 ^ r * 3 ^ J := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hl.le)
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hr h1) (Nat.zero_le _)

/-- **The density form.**  For a unit twist, in column `J`, every block of `q (l+1) D` consecutive
rows of sites, `D = 2·3^(v-1)`, holds at least `q D` sites that are not near at scale `r`, as soon
as `v l < J` and `2^l 3^J < 3^(v l + r)`: a share `1/(l+1)` of the block. -/
@[blueprint (title := "In column J a share 1/(l+1) of every block of (l+1)·2·3^(v-1) rows is not near, for every unit twist")]
theorem card_not_near_block {c J v l r : ℕ} (hc : ¬ 3 ∣ c) (hv : 1 ≤ v) (hl : v * l < J)
    (hr : 2 ^ l * 3 ^ J < 3 ^ (v * l + r)) {a q N : ℕ} (ha1 : 1 ≤ a) (ha : 3 ^ J ≤ 2 ^ a)
    (hN : a + q * (l + 1) * (2 * 3 ^ (v - 1)) ≤ N + 1) :
    q * (2 * 3 ^ (v - 1)) ≤
      ((sites 2 3 N Set.univ \ nearSites c N r).filter fun p => p.2 = J).card := by
  classical
  obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * 3 ^ (v - 1) := ⟨_, rfl⟩
  rw [← hDdef] at hN ⊢
  have hDpos : 0 < D := by
    rw [hDdef]
    positivity
  have hJ1 : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · omega
    · exact h
  have key : ∀ p : ℕ × ℕ, ∃ k, k ≤ l ∧
      (a + p.1 + p.2 * (l + 1) * D + k * D, J) ∉ nearSites c N r := by
    intro p
    have h := periodic_stack_not_near hc hv hl hr (a + p.1 + p.2 * (l + 1) * D) N
    rw [← hDdef] at h
    exact h
  choose κ hκ₁ hκ₂ using key
  have hcard : (Finset.range D ×ˢ Finset.range q).card = q * D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => (a + p.1 + p.2 * (l + 1) * D + κ p * D, J))
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hp1 : p.1 < D := Finset.mem_range.mp hp'.1
    have hp2 : p.2 < q := Finset.mem_range.mp hp'.2
    have hk := hκ₁ p
    have hub : a + p.1 + p.2 * (l + 1) * D + κ p * D < a + q * (l + 1) * D := by
      have h1 : κ p * D ≤ l * D := Nat.mul_le_mul_right _ hk
      have h2 : (p.2 + 1) * (l + 1) * D ≤ q * (l + 1) * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp2)
      have h3 : (p.2 + 1) * (l + 1) * D = p.2 * (l + 1) * D + l * D + D := by ring
      omega
    have hrow : 3 ^ J ≤ 2 ^ (a + p.1 + p.2 * (l + 1) * D + κ p * D) :=
      ha.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hκ₂ p⟩, rfl⟩)
    exact (mem_sites (by norm_num : 2 ≤ 3)).mpr ⟨by omega, by omega, hJ1, hrow, Set.mem_univ _⟩
  · intro p hp p' hp' heq
    have hp1 : p.1 < D := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
    have hp1' : p'.1 < D := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp')).1
    have hk := hκ₁ p
    have hk' := hκ₁ p'
    simp only [Prod.mk.injEq, and_true] at heq
    have hlin : p.1 + (p.2 * (l + 1) + κ p) * D = p'.1 + (p'.2 * (l + 1) + κ p') * D := by
      have e1 : (p.2 * (l + 1) + κ p) * D = p.2 * (l + 1) * D + κ p * D := by ring
      have e2 : (p'.2 * (l + 1) + κ p') * D = p'.2 * (l + 1) * D + κ p' * D := by ring
      omega
    have hmod := congrArg (fun x => x % D) hlin
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp1'] at hmod
    have hquot : p.2 * (l + 1) + κ p = p'.2 * (l + 1) + κ p' := by
      have h1 : (p.2 * (l + 1) + κ p) * D = (p'.2 * (l + 1) + κ p') * D := by omega
      exact Nat.eq_of_mul_eq_mul_right hDpos h1
    have h2 : p.2 = p'.2 := by
      rcases lt_trichotomy p.2 p'.2 with h | h | h
      · exfalso
        have h1 : (p.2 + 1) * (l + 1) ≤ p'.2 * (l + 1) := Nat.mul_le_mul_right _ h
        have h3 : (p.2 + 1) * (l + 1) = p.2 * (l + 1) + l + 1 := by ring
        omega
      · exact h
      · exfalso
        have h1 : (p'.2 + 1) * (l + 1) ≤ p.2 * (l + 1) := Nat.mul_le_mul_right _ h
        have h3 : (p'.2 + 1) * (l + 1) = p'.2 * (l + 1) + l + 1 := by ring
        omega
    exact Prod.ext hmod h2

/-- **Control: the non-unit twist `0`.**  Every residue is `0`, so `ap_stack` needs `3 ∤ c`. -/
theorem circDist_zero_twist (n J : ℕ) : circDist (0 * 2 ^ n) (3 ^ J) = 0 := by
  simp [circDist]

end NormalNumbers.ConjecturePoolDigits.TwistPeriodic
