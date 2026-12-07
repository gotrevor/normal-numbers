/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistPeriodic
import Architect

/-!
# Periodic stacks: the bound is sharp for multipliers, and open for `2^D`

`TwistPeriodic.ap_stack` uses one fact about the multiplier `g = 2^D` of a progression of rows:
`3^v` exactly divides `g - 1`.  This file shows that nothing more can be proved from that fact, and
names what is left.

* `ap_stack_mult`: the same bound for an arbitrary multiplier `G` with `3^v` exactly dividing
  `G - 1`: one of `c G^k`, `k ≤ l`, has distance `≥ (3^v/2)^l` to `0` modulo `3^J` when `v l < J`.
* `ap_stack_mult_sharp`: **it is attained.**  For every `v ≥ 1`, `l` and `J > v` there are a
  multiplier `G` with `3^v` exactly dividing `G - 1` and a unit twist `c` with every
  `c G^k`, `k ≤ l`, within `((3^v + 1)/2)^l` of `0` modulo `3^J`.  (`G ≡ a/b` with
  `a = -(3^v + 1)/2`, `b = (3^v - 1)/2`, and `c = b^l`: the residues are `a^k b^(l-k)`.)
* `circDist_le_abs`: the distance is at most the absolute value of any integer of the class.
* `PeriodicBudget` (open, a named Prop): for the multiplier `2^(2·3^(v-1))` itself the bound should
  be `3^(v l) / C` with `C` independent of `v` and `l`, in column `J = v (l + 1)`: the shallowest
  of the `l + 1` rows has depth at most `v + log₃ C`, against `v + l log₃ 2` from `ap_stack`.
* `exact_chain`, `periodicBudget_fixed`: **for each fixed `v` it holds**, with `C = 2^D + 1`.  Small
  residues make the relation `s_(k+1) ≡ G s_k` exact over `ℤ`, so `s_l = G^l s_0` is large.  The
  open content of `PeriodicBudget` is the uniformity in `v`; the constant `2^D + 1` grows doubly
  exponentially in `v`.

* `not_periodicBudget_four`: **the uniform budget fails for `C = 4`**: a unit twist at `v = 262`,
  `l = 3` with all four distances below `3^786 / 4`, checked by the kernel (`cubeIter`).
* `ApStackSharpTwo` (open): `limsup_v` of the extremal ratio is `2^l`, so the constant of
  `ap_stack` is asymptotically optimal for `2^D` itself; it implies `¬ PeriodicBudget`
  (`not_periodicBudget_of_apStackSharpTwo`).

So linear certificates on periodic stacks give exactly `ap_stack`: the loss `2^l` is attained by
special multipliers and, by the numerics and the heuristic of `ApStackSharpTwo`, approached by
`2^D` along a sparse set of `v`.  The excess it allows (`l log₃ 2` digits over the depth `v`) is
what `hyp_strip` turns into a strip of `O(r log N)` columns.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistPeriodic

open TwistReset TwistZones

/-- A signed representative of `x` modulo `M` of absolute value `circDist x M` (a copy of the
private `exists_signed` of `ConjecturePoolTwistPeriodic`). -/
theorem exists_signed_rep (x M : ℕ) (hM : 0 < M) :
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

/-- **The valuation principle for arbitrary naturals.**  `valuation_principle` with naturals `x i`
in place of the powers of two: if `3^ν ∣ Σ e_i x_i` and `3^J ∤ c Σ e_i x_i` then
`3^ν ≤ Σ |e_i| dist(c x_i)` modulo `3^J`.  Same proof. -/
theorem valuation_principle_gen {ι : Type*} (s : Finset ι) (c J ν : ℕ) (x : ι → ℕ) (e : ι → ℤ)
    (hdvd : (3 : ℤ) ^ ν ∣ ∑ i ∈ s, e i * (x i : ℤ))
    (hnd : ¬ (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ i ∈ s, e i * (x i : ℤ)) :
    (3 : ℤ) ^ ν ≤ ∑ i ∈ s, |e i| * (circDist (c * x i) (3 ^ J) : ℤ) := by
  have hνJ : ν ≤ J := by
    by_contra h
    exact hnd (((pow_dvd_pow 3 (not_le.mp h).le).trans hdvd).mul_left _)
  choose σ hσ₁ hσ₂ using fun i => exists_signed_rep (c * x i) (3 ^ J) (by positivity)
  have hJ : (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ i ∈ s, e i * (x i : ℤ) - ∑ i ∈ s, e i * σ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h := hσ₁ i
    push_cast at h
    have e1 : (c : ℤ) * (e i * (x i : ℤ)) - e i * σ i = e i * ((c : ℤ) * (x i : ℤ) - σ i) := by
      ring
    rw [e1]
    exact h.mul_left _
  have hT : (3 : ℤ) ^ ν ∣ ∑ i ∈ s, e i * σ i := by
    have h1 : (3 : ℤ) ^ ν ∣ (c : ℤ) * ∑ i ∈ s, e i * (x i : ℤ) := hdvd.mul_left _
    have h2 : (3 : ℤ) ^ ν ∣ (c : ℤ) * ∑ i ∈ s, e i * (x i : ℤ) - ∑ i ∈ s, e i * σ i :=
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
    _ = ∑ i ∈ s, |e i| * (circDist (c * x i) (3 ^ J) : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, hσ₂ i]

/-- The distance to `0` modulo `M` is at most the absolute value of any integer of the class. -/
theorem circDist_le_abs {x M : ℕ} {s : ℤ} (hM : 0 < M) (h : (M : ℤ) ∣ (x : ℤ) - s) :
    (circDist x M : ℤ) ≤ |s| := by
  obtain ⟨q, hq⟩ := h
  have hlt : x % M < M := Nat.mod_lt _ hM
  have hx : (x : ℤ) = (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod x M).symm
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ((x / M : ℕ) : ℤ) - q := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = ((x % M : ℕ) : ℤ) := ⟨_, rfl⟩
  have hs : s = ρ + (M : ℤ) * z := by
    have h1 : s = (x : ℤ) - (M : ℤ) * q := by rw [← hq]; ring
    rw [h1, hx, hz, hρ]
    ring
  have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hρ0 : (0 : ℤ) ≤ ρ := by rw [hρ]; positivity
  have hρM : ρ < (M : ℤ) := by rw [hρ]; exact_mod_cast hlt
  have hmin1 : (circDist x M : ℤ) ≤ ρ := by
    rw [hρ]
    unfold circDist
    exact_mod_cast min_le_left _ _
  have hmin2 : (circDist x M : ℤ) ≤ (M : ℤ) - ρ := by
    have h4 : ((M - x % M : ℕ) : ℤ) = (M : ℤ) - ρ := by rw [hρ, Nat.cast_sub hlt.le]
    rw [← h4]
    unfold circDist
    exact_mod_cast min_le_right _ _
  by_cases hz0 : 0 ≤ z
  · have h1 : ρ ≤ s := by
      rw [hs]
      nlinarith [mul_nonneg hMz.le hz0]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : z ≤ -1 := by
      have := Int.lt_iff_add_one_le.mp (not_le.mp hz0)
      linarith
    have h1 : s ≤ ρ - (M : ℤ) := by
      rw [hs]
      nlinarith [mul_le_mul_of_nonneg_left hz1 hMz.le]
    rw [abs_of_neg (by linarith)]
    linarith

/-- **Periodic stacks for an arbitrary multiplier.**  If `3^v` exactly divides `G - 1` and
`v l < J`, then for every unit twist `c` one of `c G^k`, `k ≤ l`, has distance at least
`(3^v / 2)^l` to `0` modulo `3^J`.  `ap_stack` is the case `G = 2^D`. -/
@[blueprint (title := "Periodic stacks for an arbitrary multiplier G with 3^v exactly dividing G - 1")]
theorem ap_stack_mult {c J v l G : ℕ} (hc : ¬ 3 ∣ c) (hG1 : 1 ≤ G) (hG : 3 ^ v ∣ G - 1)
    (hG' : ¬ 3 ^ (v + 1) ∣ G - 1) (hl : v * l < J) :
    ∃ k, k ≤ l ∧ 3 ^ (v * l) ≤ 2 ^ l * circDist (c * G ^ k) (3 ^ J) := by
  classical
  obtain ⟨u, hu⟩ := hG
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨w, rfl⟩
    exact hG' ⟨w, by rw [hu, pow_succ]; ring⟩
  have h2 : (G : ℤ) - 1 = 3 ^ v * (u : ℤ) := by
    have h1 : ((G - 1 : ℕ) : ℤ) = (G : ℤ) - 1 := by
      rw [Nat.cast_sub hG1]
      push_cast
      ring
    rw [← h1, hu]
    push_cast
    ring
  have hid : ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * ((G ^ m : ℕ) : ℤ) =
        ((3 : ℤ) ^ v * (u : ℤ)) ^ l := by
    rw [← h2, sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  have hdvd : (3 : ℤ) ^ (v * l) ∣ ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * ((G ^ m : ℕ) : ℤ) := by
    rw [hid, mul_pow, ← pow_mul]
    exact ⟨(u : ℤ) ^ l, rfl⟩
  have hnd : ¬ (3 : ℤ) ^ J ∣ (c : ℤ) * ∑ m ∈ Finset.range (l + 1),
      ((-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) * ((G ^ m : ℕ) : ℤ) := by
    rw [hid]
    intro h
    have hnat : (3 : ℕ) ^ J ∣ 3 ^ (v * l) * (c * u ^ l) := by
      have e1 : (c : ℤ) * ((3 : ℤ) ^ v * (u : ℤ)) ^ l =
          ((3 ^ (v * l) * (c * u ^ l) : ℕ) : ℤ) := by
        push_cast
        rw [mul_pow, ← pow_mul]
        ring
      rw [e1] at h
      exact_mod_cast h
    obtain ⟨t, ht⟩ : ∃ t, J = v * l + (t + 1) := ⟨J - v * l - 1, by omega⟩
    rw [ht, pow_add] at hnat
    have h3 : 3 ^ (t + 1) ∣ c * u ^ l := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hnat
    have h4 : 3 ∣ c * u ^ l := (dvd_pow_self 3 (by omega)).trans h3
    have hp : Nat.Prime 3 := by norm_num
    rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
    · exact hc h5
    · exact hu3 (Nat.Prime.dvd_of_dvd_pow hp h5)
  have hmain := valuation_principle_gen (Finset.range (l + 1)) c J (v * l)
    (fun m => G ^ m) (fun m => (-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)) hdvd hnd
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (l + 1))
    (fun m => circDist (c * G ^ m) (3 ^ J)) ⟨0, by simp⟩
  refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, ?_⟩
  have hsum : ∑ m ∈ Finset.range (l + 1),
      |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| * (circDist (c * G ^ m) (3 ^ J) : ℤ) ≤
        ((2 ^ l * circDist (c * G ^ k) (3 ^ J) : ℕ) : ℤ) := by
    have habs : ∀ m, |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| = (l.choose m : ℤ) := by
      intro m
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    calc ∑ m ∈ Finset.range (l + 1),
          |(-1 : ℤ) ^ (l - m) * (l.choose m : ℤ)| * (circDist (c * G ^ m) (3 ^ J) : ℤ)
        ≤ ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℤ) * (circDist (c * G ^ k) (3 ^ J) : ℤ) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [habs m]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hmax m hm
      _ = ((2 ^ l * circDist (c * G ^ k) (3 ^ J) : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hch : ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) = 2 ^ l := by
            exact_mod_cast Nat.sum_range_choose l
          rw [hch]
          push_cast
          ring
  have hfin : ((3 ^ (v * l) : ℕ) : ℤ) ≤ ((2 ^ l * circDist (c * G ^ k) (3 ^ J) : ℕ) : ℤ) := by
    push_cast
    push_cast at hsum
    exact hmain.trans hsum
  exact_mod_cast hfin

/-- **`ap_stack_mult` is sharp.**  For `v ≥ 1` and `J > v` there are a multiplier `G` with `3^v`
exactly dividing `G - 1` and a unit twist `c` such that every `c G^k`, `k ≤ l`, lies within
`((3^v + 1)/2)^l` of `0` modulo `3^J`; the lower bound of `ap_stack_mult` is `(3^v/2)^l`.  So the
bound of `ap_stack` cannot be improved by an argument that uses only the exact power of `3` in
`2^D - 1`. -/
@[blueprint (title := "The periodic-stack bound is attained by a multiplier congruent to a ratio of small integers")]
theorem ap_stack_mult_sharp {v J : ℕ} (hv : 1 ≤ v) (hJ : v < J) (l : ℕ) :
    ∃ G c : ℕ, 1 ≤ G ∧ ¬ 3 ∣ c ∧ 3 ^ v ∣ G - 1 ∧ ¬ 3 ^ (v + 1) ∣ G - 1 ∧
      ∀ k, k ≤ l → circDist (c * G ^ k) (3 ^ J) ≤ ((3 ^ v + 1) / 2) ^ l := by
  have hp : Nat.Prime 3 := by norm_num
  -- `A = (3^v + 1)/2`, `b = (3^v - 1)/2`, `A + b = 3^v`, `A = b + 1`
  obtain ⟨b, hb⟩ : ∃ b, 3 ^ v = 2 * b + 1 := by
    have hodd : 3 ^ v % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    exact ⟨3 ^ v / 2, by omega⟩
  have hA : (3 ^ v + 1) / 2 = b + 1 := by omega
  have h3v : 3 ∣ 3 ^ v := dvd_pow_self 3 (by omega)
  have hb3 : ¬ 3 ∣ b := by
    intro h
    omega
  have hbpos : 1 ≤ b := by
    have : 3 ≤ 3 ^ v := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    omega
  have hcop : Nat.Coprime b (3 ^ J) :=
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr hb3).symm).pow_right J
  have hJ1 : 1 < 3 ^ J := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨b', -, hb'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hJ1
  have hb'pos : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h] at hb'
      simp at hb'
    · exact h
  have hM1 : 1 ≤ 3 ^ J := hJ1.le
  -- the multiplier
  obtain ⟨G, hGdef⟩ : ∃ G, G = b' * ((b + 1) * (3 ^ J - 1)) := ⟨_, rfl⟩
  have hGpos : 1 ≤ G := by
    rw [hGdef]
    have h1 : 1 ≤ 3 ^ J - 1 := by omega
    exact Nat.mul_pos hb'pos (Nat.mul_pos (by omega) h1)
  -- `b G ≡ -(b + 1)` modulo `3^J`
  have hkey : ((3 ^ J : ℕ) : ℤ) ∣ (b : ℤ) * (G : ℤ) + ((b : ℤ) + 1) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (b : ℤ) * (b' : ℤ) = 1 + ((3 ^ J : ℕ) : ℤ) * q := by
      refine ⟨((b * b' / 3 ^ J : ℕ) : ℤ), ?_⟩
      have h1 := Nat.div_add_mod (b * b') (3 ^ J)
      rw [hb'] at h1
      have h2 : ((b * b' : ℕ) : ℤ) = ((3 ^ J * (b * b' / 3 ^ J) + 1 : ℕ) : ℤ) := by rw [h1]
      push_cast at h2 ⊢
      linarith
    have hG : (G : ℤ) = (b' : ℤ) * (((b : ℤ) + 1) * (((3 ^ J : ℕ) : ℤ) - 1)) := by
      rw [hGdef]
      push_cast [Nat.cast_sub hM1]
      ring
    refine ⟨((b : ℤ) + 1) * (1 + q * (((3 ^ J : ℕ) : ℤ) - 1)), ?_⟩
    rw [hG]
    have e1 : (b : ℤ) * ((b' : ℤ) * (((b : ℤ) + 1) * (((3 ^ J : ℕ) : ℤ) - 1))) =
        ((b : ℤ) * (b' : ℤ)) * (((b : ℤ) + 1) * (((3 ^ J : ℕ) : ℤ) - 1)) := by ring
    rw [e1, hq]
    ring
  -- `b (G - 1) + 3^v ≡ 0` modulo `3^J`
  have hkey2 : ((3 ^ J : ℕ) : ℤ) ∣ (b : ℤ) * ((G : ℤ) - 1) + ((3 ^ v : ℕ) : ℤ) := by
    have e : (b : ℤ) * ((G : ℤ) - 1) + ((3 ^ v : ℕ) : ℤ) = (b : ℤ) * (G : ℤ) + ((b : ℤ) + 1) := by
      rw [hb]
      push_cast
      ring
    rw [e]
    exact hkey
  obtain ⟨w, hw⟩ : ∃ w, J = v + (w + 1) := ⟨J - v - 1, by omega⟩
  -- `b (G - 1) = 3^v (3^(w+1) m - 1)`
  obtain ⟨m, hm⟩ := hkey2
  have hfac : (b : ℤ) * ((G : ℤ) - 1) = ((3 ^ v : ℕ) : ℤ) * (3 ^ (w + 1) * m - 1) := by
    have h1 : (b : ℤ) * ((G : ℤ) - 1) = ((3 ^ J : ℕ) : ℤ) * m - ((3 ^ v : ℕ) : ℤ) := by linarith
    rw [h1, hw]
    push_cast
    ring
  have hGcast : ((G - 1 : ℕ) : ℤ) = (G : ℤ) - 1 := by
    rw [Nat.cast_sub hGpos]
    push_cast
    ring
  have hcopv : Nat.Coprime (3 ^ v) b :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb3).pow_left v
  have hdvdG : 3 ^ v ∣ G - 1 := by
    have h1 : ((3 ^ v : ℕ) : ℤ) ∣ ((b * (G - 1) : ℕ) : ℤ) := by
      push_cast
      rw [hGcast, hfac]
      exact Dvd.intro _ rfl
    have h2 : 3 ^ v ∣ b * (G - 1) := by exact_mod_cast h1
    exact hcopv.dvd_of_dvd_mul_left h2
  have hndvdG : ¬ 3 ^ (v + 1) ∣ G - 1 := by
    intro h
    have h1 : ((3 ^ (v + 1) : ℕ) : ℤ) ∣ (b : ℤ) * ((G : ℤ) - 1) := by
      rw [← hGcast]
      exact Dvd.dvd.mul_left (by exact_mod_cast h) _
    rw [hfac] at h1
    have h2 : ((3 ^ (v + 1) : ℕ) : ℤ) = ((3 ^ v : ℕ) : ℤ) * 3 := by
      push_cast
      ring
    rw [h2] at h1
    have h3 : (3 : ℤ) ∣ 3 ^ (w + 1) * m - 1 :=
      (mul_dvd_mul_iff_left (by positivity)).mp h1
    have h4 : (3 : ℤ) ∣ 3 ^ (w + 1) * m := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) m
    have h5 : (3 : ℤ) ∣ 1 := by
      have := dvd_sub h4 h3
      simp at this
    norm_num at h5
  refine ⟨G, b ^ l, hGpos, fun h => hb3 (Nat.Prime.dvd_of_dvd_pow hp h), hdvdG, hndvdG, ?_⟩
  intro k hk
  -- `b^l G^k ≡ b^(l-k) (-(b+1))^k`
  have hmod : ((3 ^ J : ℕ) : ℤ) ∣ (((b ^ l * G ^ k : ℕ)) : ℤ) -
      (b : ℤ) ^ (l - k) * (-((b : ℤ) + 1)) ^ k := by
    have h1 : ((3 ^ J : ℕ) : ℤ) ∣ ((b : ℤ) * (G : ℤ)) ^ k - (-((b : ℤ) + 1)) ^ k := by
      have h0 : ((3 ^ J : ℕ) : ℤ) ∣ (b : ℤ) * (G : ℤ) - (-((b : ℤ) + 1)) := by
        have e : (b : ℤ) * (G : ℤ) - (-((b : ℤ) + 1)) = (b : ℤ) * (G : ℤ) + ((b : ℤ) + 1) := by ring
        rw [e]
        exact hkey
      exact h0.trans (sub_dvd_pow_sub_pow _ _ k)
    have e : (((b ^ l * G ^ k : ℕ)) : ℤ) - (b : ℤ) ^ (l - k) * (-((b : ℤ) + 1)) ^ k =
        (b : ℤ) ^ (l - k) * (((b : ℤ) * (G : ℤ)) ^ k - (-((b : ℤ) + 1)) ^ k) := by
      obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
      rw [Nat.add_sub_cancel_left]
      push_cast
      ring
    rw [e]
    exact h1.mul_left _
  have hle := circDist_le_abs (by positivity : 0 < 3 ^ J) hmod
  have habs : |(b : ℤ) ^ (l - k) * (-((b : ℤ) + 1)) ^ k| ≤ (((b + 1) ^ l : ℕ) : ℤ) := by
    rw [abs_mul, abs_pow, abs_pow, abs_neg]
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
    rw [abs_of_nonneg hb0, abs_of_nonneg (by linarith : (0 : ℤ) ≤ (b : ℤ) + 1)]
    obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
    rw [Nat.add_sub_cancel_left]
    push_cast
    have h1 : (b : ℤ) ^ d ≤ ((b : ℤ) + 1) ^ d := pow_le_pow_left₀ hb0 (by linarith) d
    have h2 : (0 : ℤ) ≤ ((b : ℤ) + 1) ^ k := by positivity
    calc (b : ℤ) ^ d * ((b : ℤ) + 1) ^ k ≤ ((b : ℤ) + 1) ^ d * ((b : ℤ) + 1) ^ k :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ((b : ℤ) + 1) ^ (k + d) := by ring
  rw [hA]
  exact_mod_cast hle.trans habs

/-- **The budget of a periodic stack** (named Prop, open; not asserted).  For the multiplier
`2^(2·3^(v-1))` itself, in column `J = v (l + 1)`: one of the `l + 1` rows `k·2·3^(v-1)`, `k ≤ l`,
has distance at least `3^(v l) / C`, with `C` independent of `v` and `l`.  In depths: the
shallowest row of a periodic stack of `l + 1` rows in column `v (l + 1)` has depth at most
`v + log₃ C`.  (It bounds one row, not the sum of the depths; the column budget is a statement
about the sum.)  `ap_stack` proves it with `2^l` in place of `C`; `ap_stack_mult_sharp` shows that
`2^l` cannot be lowered for a general multiplier; `periodicBudget_fixed` proves it with a constant
`2^D + 1` that depends on `v`.

Evidence (exact integers; evidence only).  Lap 18, exhaustive over the unit residues for small
`v`: the ratio `3^(v l)` over the minimum of the maximal distance is between `1.27` and `1.59` for
`v = 1`, `l ≤ 14`, below `2.38` for `v = 2`, `l ≤ 8`, below `2.8` for `v = 3, 4`.  For fixed `v`
that is `periodicBudget_fixed`.  Lap 19, the lifting search over `v ≤ 300` (`ApStackSharpTwo`):
the ratio reaches `3.34` at `l = 2` and `4.52` at `l = 3`, growing with `v`, and
`not_periodicBudget_four` certifies in the kernel that `C = 4` fails.

**Believed false**: `ApStackSharpTwo` (`limsup_v` of the ratio is
`2^l`, open) implies its negation (`not_periodicBudget_of_apStackSharpTwo`).  What survives is
`periodicBudget_fixed` (each `v`, uniformly in `l`) and the constant `2^l` of `ap_stack`, which
would then be optimal for `2^D` as well.  By transference the statement is that the last
successive minimum of the lattice of relations `{e : Σ e_k g^k ≡ 0 mod 3^J}` is `O(3^v)`; a
relation with coefficients below `2^D / 2` is a multiple of `3^J` whose digits in base `2^D` are
those coefficients.  Control: for the multiplier of `ap_stack_mult_sharp` the statement is false. -/
def PeriodicBudget : Prop :=
  ∃ C : ℕ, ∀ c v l : ℕ, ¬ 3 ∣ c → 1 ≤ v →
    ∃ k, k ≤ l ∧
      3 ^ (v * l) ≤ C * circDist (c * 2 ^ (k * (2 * 3 ^ (v - 1)))) (3 ^ (v * (l + 1)))

/-- `ap_stack` in the shape of `PeriodicBudget`, with `2^l` in place of the constant. -/
theorem periodicBudget_weak {c v l : ℕ} (hc : ¬ 3 ∣ c) (hv : 1 ≤ v) :
    ∃ k, k ≤ l ∧
      3 ^ (v * l) ≤ 2 ^ l * circDist (c * 2 ^ (k * (2 * 3 ^ (v - 1)))) (3 ^ (v * (l + 1))) := by
  have hl : v * l < v * (l + 1) := by
    have : v * (l + 1) = v * l + v := by ring
    omega
  obtain ⟨k, hk, h⟩ := ap_stack hc (three_pow_dvd_period hv) (not_three_pow_succ_dvd_period hv)
    hl 0
  refine ⟨k, hk, ?_⟩
  rw [Nat.zero_add] at h
  exact h

/-- **Small relations are exact.**  If every residue `c G^k`, `k ≤ l`, lies within `S` of `0`
modulo `3^J`, with `(G + 1) S < 3^J` and `3^J ∤ c`, then `G^l ≤ S`: the signed residues satisfy
`s_(k+1) = G s_k` over `ℤ` (the difference is a multiple of `3^J` of absolute value below `3^J`),
so `s_l = G^l s_0` with `s_0 ≠ 0`. -/
theorem exact_chain {c J G l S : ℕ} (hc : ¬ 3 ^ J ∣ c)
    (hS : ∀ k, k ≤ l → circDist (c * G ^ k) (3 ^ J) ≤ S) (hGS : (G + 1) * S < 3 ^ J) :
    G ^ l ≤ S := by
  have hM : 0 < 3 ^ J := by positivity
  choose σ hσ₁ hσ₂ using fun k => exists_signed_rep (c * G ^ k) (3 ^ J) hM
  have hbd : ∀ k, k ≤ l → |σ k| ≤ (S : ℤ) := by
    intro k hk
    rw [hσ₂ k]
    exact_mod_cast hS k hk
  have hstep : ∀ k, k < l → σ (k + 1) = (G : ℤ) * σ k := by
    intro k hk
    have h1 : ((3 ^ J : ℕ) : ℤ) ∣ σ (k + 1) - (G : ℤ) * σ k := by
      have a1 := hσ₁ (k + 1)
      have a2 := hσ₁ k
      have e : σ (k + 1) - (G : ℤ) * σ k =
          (G : ℤ) * (((c * G ^ k : ℕ) : ℤ) - σ k) - (((c * G ^ (k + 1) : ℕ) : ℤ) - σ (k + 1)) := by
        push_cast
        ring
      rw [e]
      exact dvd_sub (a2.mul_left _) a1
    have h2 : |σ (k + 1) - (G : ℤ) * σ k| < ((3 ^ J : ℕ) : ℤ) := by
      have b1 := hbd (k + 1) (by omega)
      have b2 := hbd k hk.le
      have hG0 : (0 : ℤ) ≤ (G : ℤ) := by positivity
      calc |σ (k + 1) - (G : ℤ) * σ k| ≤ |σ (k + 1)| + |(G : ℤ) * σ k| := abs_sub _ _
        _ = |σ (k + 1)| + (G : ℤ) * |σ k| := by rw [abs_mul, abs_of_nonneg hG0]
        _ ≤ (S : ℤ) + (G : ℤ) * (S : ℤ) := by nlinarith
        _ = (((G + 1) * S : ℕ) : ℤ) := by push_cast; ring
        _ < ((3 ^ J : ℕ) : ℤ) := by exact_mod_cast hGS
    have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
    linarith
  have hchain : ∀ k, k ≤ l → σ k = (G : ℤ) ^ k * σ 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hstep k (by omega), ih (by omega), pow_succ]
      ring
  have h0 : σ 0 ≠ 0 := by
    intro h
    have a := hσ₁ 0
    rw [h, sub_zero, pow_zero, mul_one] at a
    exact hc (by exact_mod_cast a)
  have hl := hbd l le_rfl
  rw [hchain l le_rfl, abs_mul, abs_pow, Nat.abs_cast] at hl
  have h1 : (1 : ℤ) ≤ |σ 0| := Int.one_le_abs h0
  have hGl : (0 : ℤ) ≤ (G : ℤ) ^ l := by positivity
  have h2 : ((G ^ l : ℕ) : ℤ) ≤ (S : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast h2

/-- **`PeriodicBudget` for each fixed `v`**, with the constant `2^D + 1`, `D = 2·3^(v-1)`.  Either
the largest of the `l + 1` distances, `S`, has `(2^D + 1) S ≥ 3^J ≥ 3^(v l)`, or `exact_chain`
gives `S ≥ (2^D)^l ≥ 3^(v l)`.  So the open content of `PeriodicBudget` is the uniformity in `v`. -/
@[blueprint (title := "The periodic budget holds for each fixed period, with a constant depending on the period")]
theorem periodicBudget_fixed {v : ℕ} (hv : 1 ≤ v) {c l : ℕ} (hc : ¬ 3 ∣ c) :
    ∃ k, k ≤ l ∧
      3 ^ (v * l) ≤ (2 ^ (2 * 3 ^ (v - 1)) + 1) *
        circDist (c * 2 ^ (k * (2 * 3 ^ (v - 1)))) (3 ^ (v * (l + 1))) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * 3 ^ (v - 1) := ⟨_, rfl⟩
  rw [← hD]
  have hJ : 0 < v * (l + 1) := Nat.mul_pos (by omega) (by omega)
  have hc' : ¬ 3 ^ (v * (l + 1)) ∣ c := fun h => hc ((dvd_pow_self 3 (by omega)).trans h)
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (l + 1))
    (fun m => circDist (c * 2 ^ (m * D)) (3 ^ (v * (l + 1)))) ⟨0, by simp⟩
  refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, ?_⟩
  set S := circDist (c * 2 ^ (k * D)) (3 ^ (v * (l + 1))) with hSdef
  have hG : 3 ^ v ≤ 2 ^ D := by
    have h1 : 3 ^ v ∣ 2 ^ D - 1 := by rw [hD]; exact three_pow_dvd_period hv
    have h2 : 0 < 2 ^ D - 1 := by
      have : 2 ≤ 2 ^ D := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) (by
              rw [hD]
              have : 0 < 3 ^ (v - 1) := by positivity
              omega)
      omega
    have := Nat.le_of_dvd h2 h1
    omega
  by_cases hcase : (2 ^ D + 1) * S < 3 ^ (v * (l + 1))
  · have hS : ∀ m, m ≤ l → circDist (c * (2 ^ D) ^ m) (3 ^ (v * (l + 1))) ≤ S := by
      intro m hm
      have := hmax m (Finset.mem_range.mpr (by omega))
      rw [← pow_mul, mul_comm D m]
      exact this
    have h1 := exact_chain hc' hS hcase
    have h2 : 3 ^ (v * l) ≤ (2 ^ D) ^ l := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hG l
    calc 3 ^ (v * l) ≤ S := h2.trans h1
      _ ≤ (2 ^ D + 1) * S := Nat.le_mul_of_pos_left _ (by positivity)
  · have h1 : 3 ^ (v * l) ≤ 3 ^ (v * (l + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    exact h1.trans (not_lt.mp hcase)

/-! ### The uniform budget fails for the constant `4`

`periodicBudget_fixed` proves the budget for each `v` with a constant that depends on `v`.  For a
uniform constant the evidence points the other way: the extremal ratio `C_(v,l)` (the largest `C`
for which a unit twist has all `l + 1` distances below `3^(v l) / C`) keeps growing with `v`, and
`not_periodicBudget_four` certifies `C_(262,3) > 4`, which is above the ceiling `2^2` that
`ap_stack` proves for `l = 2`. -/

/-- `4^(3^n)` modulo `M`, by `n` cubings. -/
def cubeIter (M : ℕ) : ℕ → ℕ
  | 0 => 4 % M
  | n + 1 => cubeIter M n ^ 3 % M

theorem cubeIter_eq (M n : ℕ) : cubeIter M n = 4 ^ 3 ^ n % M := by
  induction n with
  | zero => simp [cubeIter]
  | succ n ih =>
    rw [cubeIter, ih, ← Nat.pow_mod, ← pow_mul, pow_succ]

/-- The residue of row `k · 2·3^n` through `cubeIter`. -/
theorem mod_row_eq (c k n M : ℕ) :
    c * 2 ^ (k * (2 * 3 ^ n)) % M = c * cubeIter M n ^ k % M := by
  have h : 2 ^ (k * (2 * 3 ^ n)) = (4 ^ 3 ^ n) ^ k := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [h, cubeIter_eq]
  conv_rhs => rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- The witness twist of `not_periodicBudget_four` (found by a lifting search over the finite
differences).  A unit modulo `3`. -/
def witness262 : ℕ :=
  39737075714165160963855304171173770397747160570420500771478687776195266747178307073990213802057211496106252100691060778990535406949886508485971534343489404336254968274514441806320354550372803135897812192043794091088753267041267130779640933529910177318852785722808376130700858744068779818848055518969072234552716885394646995335891703787252993872512115525212034100726300568442

/-- **The periodic budget fails for the constant `4`.**  For `v = 262`, `l = 3` the twist
`witness262` has all four distances below `3^786 / 4` in column `1048`.  Checked by the kernel
through `cubeIter` (261 cubings modulo `3^1048`).  Since `ap_stack` gives the constant `2^l`, this
needs `l ≥ 3`. -/
@[blueprint (title := "The uniform periodic budget fails for the constant 4 (a kernel-checked twist at v = 262, l = 3)")]
theorem not_periodicBudget_four :
    ¬ ∀ c v l : ℕ, ¬ 3 ∣ c → 1 ≤ v → ∃ k, k ≤ l ∧
      3 ^ (v * l) ≤ 4 * circDist (c * 2 ^ (k * (2 * 3 ^ (v - 1)))) (3 ^ (v * (l + 1))) := by
  intro h
  have hrow : ∀ k, k ≤ 3 → 4 * circDist (witness262 * 2 ^ (k * (2 * 3 ^ (262 - 1))))
      (3 ^ (262 * (3 + 1))) < 3 ^ (262 * 3) := by
    intro k hk
    unfold circDist
    rw [mod_row_eq]
    interval_cases k <;> decide +kernel
  obtain ⟨k, hk, hle⟩ := h witness262 262 3 (by decide +kernel) (by norm_num)
  exact absurd hle (not_le.mpr (hrow k hk))

/-- **`ap_stack` is asymptotically sharp for `2^D`** (named Prop, open; not asserted).  For every
`l` and every natural `C < 2^l` there are infinitely many `v` with a unit twist whose `l + 1`
distances in the periodic stack of column `v (l + 1)` are all below `3^(v l) / C`: the extremal
ratio `C_(v,l)` has `limsup_v C_(v,l) = 2^l`, the constant of `ap_stack`.

Heuristic: for fixed `l` the bad event at `v` asks that `s_0 u^i` modulo `3^(v (l + 1 - i))` lie in
windows of fixed relative size (`u = (2^D - 1)/3^v`), and for every `C < 2^l` the admissible
configurations of the signed residues have positive measure (for `l = 2` the corner
`σ_0 ≈ 3^(2v)/C`, `σ_1 ≈ -3^(2v)/C` works for every `C < 4`); as `v` varies these behave like
independent trials with a probability that does not decay, so Borel-Cantelli predicts infinitely
many hits.  `ap_stack_mult_sharp` attains `2^l` exactly for a multiplier congruent to a ratio of
small integers.

Evidence (exact integers, the lifting search over all `v ≤ 300`;
evidence only): the largest `C_(v,l)` found is `3.34` (`l = 2`, `v = 29`; ceiling 4), `4.52`
(`l = 3`, `v = 262`; ceiling 8), and about 30% of the `v` have `C_(v,l) > 2` for each `l` tested.
Over `v ≤ 4` (lap 18) all values were below `2.8`, which made the uniform `PeriodicBudget` look
true.  Control: `ap_stack` makes `C_(v,l) ≤ 2^l` a theorem, and the search never exceeded it. -/
def ApStackSharpTwo : Prop :=
  ∀ l C : ℕ, C < 2 ^ l → ∀ v₀ : ℕ, ∃ v, v₀ ≤ v ∧ 1 ≤ v ∧ ∃ c, ¬ 3 ∣ c ∧
    ∀ k, k ≤ l → C * circDist (c * 2 ^ (k * (2 * 3 ^ (v - 1)))) (3 ^ (v * (l + 1))) < 3 ^ (v * l)

/-- If `ap_stack` is asymptotically sharp for `2^D`, the uniform periodic budget is false. -/
theorem not_periodicBudget_of_apStackSharpTwo (h : ApStackSharpTwo) : ¬ PeriodicBudget := by
  rintro ⟨C, hC⟩
  obtain ⟨v, -, hv, c, hc, hall⟩ := h C C Nat.lt_two_pow_self 0
  obtain ⟨k, hk, hle⟩ := hC c v C hc hv
  exact absurd hle (not_le.mpr (hall k hk))

end NormalNumbers.ConjecturePoolDigits.TwistPeriodic
