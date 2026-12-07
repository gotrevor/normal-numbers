/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap
import NormalNumbers.SqrtTwoRoutes.AllPhaseRidout

/-!
# One semiprime numerator can suffice: the residue dynamics of the Newton cuts

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`AllPhaseFixedGap.slow_infinitely_cycle` uses only two consecutive cuts across a digit `1`.  The
whole digit sequence carries more: `p_(N+1) = 2 p_N + d_(N+1)`, so between consecutive digits `1`
the residues of `p_N` only double.  If every late `p_N` shares a prime with the numerator
`s = c r`, then each digit `1` moves the shared prime from `c` to `r` or back, and the residue of
`p` modulo the prime just left is `1` at the switch, so the next switch needs `2^j ≡ -1` modulo
it.  Hence (`star_dyn`, three digits `1` after the threshold suffice):

**POSITIVE (kernel), unconditional.**  `slow_infinitely_star`: admissible numerators `c r₁` and
`c r₂` (primes; `r₁ = r₂` allowed) for the gap `m` give infinitely many cuts with a unit avoiding
`11` for `ℓ + m` digits, provided `c ∤ 2^j + 1` for all `j`, or no `j` has `r₁, r₂ ∣ 2^j + 1`.
`no_neg_one`: a prime with odd multiplicative order of `2` (`7, 23, 31, 47, 71, 73, …`) never
divides `2^j + 1`.  So ONE admissible semiprime with such a factor replaces a prime numerator or an
odd cycle; `star22`: `s = 6181 = 7 · 883` at `m = 22`.  `slow_infinitely_pair`: two DISJOINT
admissible semiprimes switch together, so every prime may have even order provided the `2`-adic
valuations of the orders mismatch in both alignments (`pair16`: `377 = 13 · 29` and
`7617 = 3 · 2539` at `m = 16`).

**A `q`-free reduction of the crux (kernel, conditional).**  `slow_of_prime_pair`: two distinct
admissible primes with `s₁ s₂ > q` cannot both divide `q`, so EVERY core of that size has a unit
avoiding `11` for `ℓ + m` digits, with no dynamics and no `ω` bound.  `PrimePairs δ` (open; it
names no cut and no core) asks for such a pair at gap `m ≥ δ L` below `2^L` for every large `L`;
`failsLate_of_primePairs`: `RidoutDyadic` and `PrimePairs δ` give `AllPhaseFailsLate`.  Numerics
(`experiments/allphase/prime_pairs.c`, exhaustive over fibbinary `A`): at `δ = 1/4` the count of
admissible primes in `(2^((L+1)/2), 2^(L-m-2)]` is 65, 576, 5842, 43238 for `L = 24, 32, 40, 46`;
at `δ = 0.4` it is 48 (L = 40) and 309 (L = 46); at `δ = 0.45`, L = 46 the range has none, so the
premise can fail.  Heuristic growth `2^(0.44 L)/L` for `δ = 1/4`.  Proving it is a
quantitative primes-in-a-fibbinary-Bohr-set statement, the arithmetic barrier of the whole row.
`coprime_of_rough`, `failsLate_of_rough`: primes are not needed, only pairwise coprime numerators
whose prime factors all reach `2^w` with `L + 1 ≤ w · #S` (`RoughFamilies δ`, open), a sieve
fundamental-lemma input; its Fourier proof would need pointwise decay of the fibbinary transform
at rational multiples of `√2`, the barrier recorded for the sieve route.

Exhaustive residue-automaton control
(`experiments/allphase/automaton.py`): the condition is exactly the automaton certificate for 120
pairs and 168 stars of small primes (54 and 152 certified, 0 mismatches).  Numerically
(`experiments/allphase/semiprime_odd.py`) about a fifth of admissible numerators qualify at every
`m ≤ 22`, as many as prime powers.  Scope: a different input for a fixed `m`, not a larger delay
than `plus57`; admissible numerators of this kind for EVERY `m` remain open (an almost-prime
problem in a fibbinary Bohr set).
-/

namespace NormalNumbers.SqrtTwoRoutes.AllPhaseStar

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

/-- A digit `0` after the cut doubles `p`. -/
theorem pN_succ_of_lt_half (N : ℕ) (h : uN N < 1 / 2) : pN (N + 1) = 2 * pN N := by
  have h1 := pN_le (N + 1)
  have h2 := lt_pN_add_one (N + 1)
  have hu := uN_mem N
  have hx : (2 : ℝ) ^ (N + 1) * √2 = 2 * pN N + 2 * uN N := by unfold uN; rw [pow_succ]; ring
  rw [hx] at h1 h2
  have ha : ((pN (N + 1) : ℕ) : ℝ) < 2 * pN N + 1 := by linarith
  have hb : (2 * pN N : ℝ) < pN (N + 1) + 1 := by linarith
  have ha' : pN (N + 1) < 2 * pN N + 1 := by exact_mod_cast ha
  have hb' : 2 * pN N < pN (N + 1) + 1 := by exact_mod_cast hb
  omega

/-- The next digit `1`: some `M > N` has `1/2 ≤ u_M` and `p_M = 2^a p_(N+1)`. -/
theorem next_one (N : ℕ) : ∃ M, N < M ∧ 1 / 2 ≤ uN M ∧ ∃ a, pN M = 2 ^ a * pN (N + 1) := by
  classical
  have hex : ∃ M, N + 1 ≤ M ∧ 1 / 2 ≤ uN M := by
    obtain ⟨K, hK, hd⟩ := RigidRatio.exists_one_digit irrational_sqrt_two (N + 1)
    exact ⟨K, hK, digit_one_iff K hd⟩
  set M := Nat.find hex
  obtain ⟨hM1, hM2⟩ := Nat.find_spec hex
  have hz : ∀ i, N + 1 + i ≤ M → pN (N + 1 + i) = 2 ^ i * pN (N + 1) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hlt : uN (N + 1 + i) < 1 / 2 := by
        by_contra hc
        exact Nat.find_min hex (show N + 1 + i < M by omega) ⟨by omega, not_lt.1 hc⟩
      rw [show N + 1 + (i + 1) = N + 1 + i + 1 by omega, pN_succ_of_lt_half _ hlt,
        ih (by omega), pow_succ]
      ring
  refine ⟨M, by omega, hM2, M - (N + 1), ?_⟩
  have := hz (M - (N + 1)) (by omega)
  rwa [show N + 1 + (M - (N + 1)) = M by omega] at this

/-- `t ∣ X` forbids `t ∣ 2^g X + 1` for `t > 1`. -/
theorem not_dvd_succ (t X g : ℕ) (ht : 1 < t) (h : t ∣ X) : ¬ t ∣ 2 ^ g * X + 1 := by
  intro h'
  have := (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).1 h'
  have := Nat.le_of_dvd one_pos this
  omega

/-- **The number theory of three switches.**  With `X₁ = 2 X₀ + 1`, `X₂ = 2^(a+1) X₁ + 1`,
`X₃ = 2^(b+1) X₂ + 1` (three digits `1`, zeros between), not all four can meet both `c r₁`
and `c r₂` under the condition on `c` or on `r₁, r₂`. -/
theorem star_core (c r₁ r₂ X₀ a b : ℕ) (hc : 1 < c) (h1 : 1 < r₁)
    (hcond : (∀ j, ¬ c ∣ 2 ^ j + 1) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1))
    (H : ∀ X ∈ [X₀, 2 * X₀ + 1, 2 ^ (a + 1) * (2 * X₀ + 1) + 1,
      2 ^ (b + 1) * (2 ^ (a + 1) * (2 * X₀ + 1) + 1) + 1], c ∣ X ∨ (r₁ ∣ X ∧ r₂ ∣ X)) :
    False := by
  set X₁ := 2 * X₀ + 1 with hX₁
  set X₂ := 2 ^ (a + 1) * X₁ + 1 with hX₂
  set X₃ := 2 ^ (b + 1) * X₂ + 1 with hX₃
  have H0 := H X₀ (by simp)
  have H1 := H X₁ (by simp)
  have H2 := H X₂ (by simp)
  have H3 := H X₃ (by simp)
  have e2 : X₂ = 2 ^ (a + 2) * X₀ + (2 ^ (a + 1) + 1) := by
    rw [hX₂, hX₁, pow_succ 2 (a + 1)]; ring
  have e3 : X₃ = 2 ^ (a + b + 2) * X₁ + (2 ^ (b + 1) + 1) := by
    rw [hX₃, hX₂, show a + b + 2 = (b + 1) + (a + 1) by omega, pow_add]; ring
  have f2 : ∀ t, t ∣ X₀ → t ∣ X₂ → t ∣ 2 ^ (a + 1) + 1 := fun t h h' =>
    (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).1 (e2 ▸ h')
  have f3 : ∀ t, t ∣ X₁ → t ∣ X₃ → t ∣ 2 ^ (b + 1) + 1 := fun t h h' =>
    (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).1 (e3 ▸ h')
  have n1 : ∀ t, 1 < t → t ∣ X₀ → ¬ t ∣ X₁ := fun t ht h => by
    have := not_dvd_succ t X₀ 1 ht h; rwa [pow_one] at this
  have n2 : ∀ t, 1 < t → t ∣ X₁ → ¬ t ∣ X₂ := fun t ht h => not_dvd_succ t X₁ _ ht h
  have n3 : ∀ t, 1 < t → t ∣ X₂ → ¬ t ∣ X₃ := fun t ht h => not_dvd_succ t X₂ _ ht h
  by_cases hc0 : c ∣ X₀
  · -- `c` at the start: then `r₁ r₂` at `X₁`, `c` at `X₂`, `r₁ r₂` at `X₃`.
    have hr1 : r₁ ∣ X₁ ∧ r₂ ∣ X₁ := H1.resolve_left (n1 c hc hc0)
    have hc2 : c ∣ X₂ := H2.resolve_right fun h => n2 r₁ h1 hr1.1 h.1
    have hr3 : r₁ ∣ X₃ ∧ r₂ ∣ X₃ := H3.resolve_left (n3 c hc hc2)
    rcases hcond with hcc | hrr
    · exact hcc (a + 1) (f2 c hc0 hc2)
    · exact hrr (b + 1) ⟨f3 r₁ hr1.1 hr3.1, f3 r₂ hr1.2 hr3.2⟩
  · -- `r₁ r₂` at the start: then `c` at `X₁`, `r₁ r₂` at `X₂`, `c` at `X₃`.
    have hr0 : r₁ ∣ X₀ ∧ r₂ ∣ X₀ := H0.resolve_left hc0
    have hc1 : c ∣ X₁ := H1.resolve_right fun h => n1 r₁ h1 hr0.1 h.1
    have hr2 : r₁ ∣ X₂ ∧ r₂ ∣ X₂ := H2.resolve_left (n2 c hc hc1)
    have hc3 : c ∣ X₃ := H3.resolve_right fun h => n3 r₁ h1 hr2.1 h.1
    rcases hcond with hcc | hrr
    · exact hcc (b + 1) (f3 c hc1 hc3)
    · exact hrr (a + 1) ⟨f2 r₁ hr0.1 hr2.1, f2 r₂ hr0.2 hr2.2⟩

/-- **Residue dynamics.**  Under the condition, not every late `p_N` is divisible by `c` or by
both `r₁, r₂`. -/
theorem star_dyn (c r₁ r₂ N₁ : ℕ) (hc : 1 < c) (h1 : 1 < r₁)
    (hcond : (∀ j, ¬ c ∣ 2 ^ j + 1) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1))
    (H : ∀ N, N₁ ≤ N → c ∣ pN N ∨ (r₁ ∣ pN N ∧ r₂ ∣ pN N)) : False := by
  obtain ⟨Na, hNa, hda⟩ := RigidRatio.exists_one_digit irrational_sqrt_two N₁
  have hua := digit_one_iff Na hda
  obtain ⟨Nb, hab, hub, a, hpb⟩ := next_one Na
  obtain ⟨Nc, hbc, huc, b, hpc⟩ := next_one Nb
  have p1 := pN_succ_of_half Na hua
  have p2 : pN (Nb + 1) = 2 ^ (a + 1) * (2 * pN Na + 1) + 1 := by
    rw [pN_succ_of_half Nb hub, hpb, p1, pow_succ]; ring
  have p3 : pN (Nc + 1) = 2 ^ (b + 1) * pN (Nb + 1) + 1 := by
    rw [pN_succ_of_half Nc huc, hpc, pow_succ]; ring
  refine star_core c r₁ r₂ (pN Na) a b hc h1 hcond fun X hX => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact H Na hNa
  · rw [← p1]; exact H _ (by omega)
  · rw [← p2]; exact H _ (by omega)
  · rw [← p2, ← p3]; exact H _ (by omega)

/-- **Odd order.**  If `2^n ≡ 1 (mod r)` with `n` odd and `r ∤ 2`, no `2^j + 1` is divisible
by `r`. -/
theorem no_neg_one (r n : ℕ) (hr : ¬ r ∣ 2) (hn : n % 2 = 1) (h : 2 ^ n % r = 1) (j : ℕ) :
    ¬ r ∣ 2 ^ j + 1 := by
  intro hd
  have h1 : ((2 : ZMod r)) ^ n = 1 := by
    have := ZMod.natCast_mod (2 ^ n) r
    rw [h] at this; push_cast at this; exact this.symm
  have h2 : ((2 : ZMod r)) ^ j = -1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ j + 1) r).2 hd
    push_cast at this; exact eq_neg_of_add_eq_zero_left this
  have h3 : (1 : ZMod r) = -1 := by
    calc (1 : ZMod r) = (2 ^ n) ^ j := by rw [h1, one_pow]
      _ = (2 ^ j) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = -1 := by rw [h2]; exact Odd.neg_one_pow (Nat.odd_iff.2 hn)
  have h4 : ((2 : ℕ) : ZMod r) = 0 := by
    push_cast; linear_combination h3
  exact hr ((ZMod.natCast_eq_zero_iff 2 r).1 h4)

/-- **Infinitely many slow cuts from a star of two admissible semiprimes.**  `c r₁` and `c r₂`
meet `approx_slow_gen`'s squared margins for the gap `m` with fibbinary `A₁, A₂`. -/
theorem slow_infinitely_star (m c r₁ r₂ A₁ A₂ : ℕ) (hc : c.Prime) (hr1 : r₁.Prime)
    (hr2 : r₂.Prime)
    (hcond : (∀ j, ¬ c ∣ 2 ^ j + 1) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1))
    (hA1 : A₁ &&& (A₁ >>> 1) = 0) (hA2 : A₂ &&& (A₂ >>> 1) = 0)
    (l1 : 2 * A₁ ^ 2 < (2 ^ m * (c * r₁)) ^ 2)
    (u1 : 16 * (2 ^ m * (c * r₁)) ^ 2 < 2 * (4 * A₁ + 3) ^ 2)
    (l2 : 2 * A₂ ^ 2 < (2 ^ m * (c * r₂)) ^ 2)
    (u2 : 16 * (2 ^ m * (c * r₂)) ^ 2 < 2 * (4 * A₂ + 3) ^ 2) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + m + 1) := by
  set s₁ := c * r₁
  set s₂ := c * r₂
  set t := m + 2 + s₁ + s₂ + 4
  set N₁ := max N₀ (max 4 (2 * t))
  have hN0 : N₀ ≤ N₁ := le_max_left _ _
  have hN4 : 4 ≤ N₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNt : 2 * t ≤ N₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbig : ∀ M, N₁ ≤ M → 2 ^ t ≤ q M := by
    intro M hM
    have hl := ell_half M (by omega)
    have hm := (mantissa M (by omega)).1
    have : 2 ^ t ≤ 2 ^ (M - e M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsize : ∀ s, s ≤ s₁ + s₂ → ∀ M, N₁ ≤ M → 2 ^ (m + 2) * s ≤ q M ∧ 16 ≤ q M := by
    intro s hs M hM
    have h := hbig M hM
    have hs' : s₁ + s₂ < 2 ^ (s₁ + s₂) := Nat.lt_two_pow_self
    constructor
    · calc 2 ^ (m + 2) * s ≤ 2 ^ (m + 2) * 2 ^ (s₁ + s₂) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (m + 2 + (s₁ + s₂)) := by rw [← pow_add]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
    · calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
  obtain ⟨ml1, mh1⟩ := margins_of_sq _ _ l1 u1
  obtain ⟨ml2, mh2⟩ := margins_of_sq _ _ l2 u2
  push_cast at ml1 mh1 ml2 mh2
  have hpos1 : 0 < s₁ := Nat.mul_pos hc.pos hr1.pos
  have hpos2 : 0 < s₂ := Nat.mul_pos hc.pos hr2.pos
  by_contra hcon
  push Not at hcon
  have hdiv : ∀ N, N₁ ≤ N → c ∣ pN N ∨ (r₁ ∣ pN N ∧ r₂ ∣ pN N) := by
    intro N hN
    have hcop : ∀ s A, 0 < s → s ≤ s₁ + s₂ → A &&& (A >>> 1) = 0 →
        (A : ℝ) * √2 < 2 ^ m * s → (2 : ℝ) ^ m * s < (A + 3 / 4) * √2 →
        ¬ Nat.Coprime s (q N) := by
      intro s A hs hs12 hA hlo hhi hco
      obtain ⟨a, b⟩ := hsize s hs12 N hN
      exact hcon N (by omega) (approx_slow_gen N m s A hs hA hlo hhi a b hco)
    have c1 := hcop s₁ A₁ hpos1 (by omega) hA1 (by exact_mod_cast ml1) (by exact_mod_cast mh1)
    have c2 := hcop s₂ A₂ hpos2 (by omega) hA2 (by exact_mod_cast ml2) (by exact_mod_cast mh2)
    have hq : ∀ t, t ∣ q N → t ∣ pN N := fun t h => by
      rw [pN_eq N]; exact dvd_mul_of_dvd_right h _
    have split : ∀ r, r.Prime → ¬ Nat.Coprime (c * r) (q N) → c ∣ q N ∨ r ∣ q N := by
      intro r hr h
      by_contra hn
      push Not at hn
      exact h (Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hc).2 hn.1)
        ((Nat.Prime.coprime_iff_not_dvd hr).2 hn.2))
    rcases split r₁ hr1 c1 with h | h
    · exact Or.inl (hq c h)
    rcases split r₂ hr2 c2 with h' | h'
    · exact Or.inl (hq c h')
    exact Or.inr ⟨hq r₁ h, hq r₂ h'⟩
  exact star_dyn c r₁ r₂ N₁ hc.one_lt hr1.one_lt hcond hdiv

/-- **One semiprime.**  An admissible `c r` with `r ∤ 2^j + 1` for all `j` suffices. -/
theorem slow_infinitely_semiprime (m c r A : ℕ) (hc : c.Prime) (hr : r.Prime)
    (hneg : ∀ j, ¬ r ∣ 2 ^ j + 1) (hA : A &&& (A >>> 1) = 0)
    (l : 2 * A ^ 2 < (2 ^ m * (c * r)) ^ 2) (u : 16 * (2 ^ m * (c * r)) ^ 2 < 2 * (4 * A + 3) ^ 2)
    (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + m + 1) :=
  slow_infinitely_star m c r r A A hc hr hr (Or.inr fun j h => hneg j h.1) hA hA l u l u N₀

/-- **Witness.**  `s = 6181 = 7 · 883` at the gap `m = 22`; `2` has order `3` modulo `7`. -/
theorem star22 (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + 22 + 1) :=
  slow_infinitely_semiprime 22 883 7 18331738369 (by norm_num) (by norm_num)
    (no_neg_one 7 3 (by norm_num) (by norm_num) (by norm_num)) (by decide) (by norm_num)
    (by norm_num) N₀

/-! ### Two disjoint semiprimes: every prime may have even order -/

/-- **One edge across three switches.**  If each of the four values meets `c r`, the prime at
`X₀` divides `2^(a+1) + 1` and the other divides `2^(b+1) + 1`. -/
theorem phase (c r X₀ a b : ℕ) (hc : 1 < c) (hr : 1 < r)
    (H : ∀ X ∈ [X₀, 2 * X₀ + 1, 2 ^ (a + 1) * (2 * X₀ + 1) + 1,
      2 ^ (b + 1) * (2 ^ (a + 1) * (2 * X₀ + 1) + 1) + 1], c ∣ X ∨ r ∣ X) :
    (c ∣ 2 ^ (a + 1) + 1 ∧ r ∣ 2 ^ (b + 1) + 1) ∨ (r ∣ 2 ^ (a + 1) + 1 ∧ c ∣ 2 ^ (b + 1) + 1) := by
  set X₁ := 2 * X₀ + 1 with hX₁
  set X₂ := 2 ^ (a + 1) * X₁ + 1 with hX₂
  set X₃ := 2 ^ (b + 1) * X₂ + 1 with hX₃
  have H0 := H X₀ (by simp)
  have H1 := H X₁ (by simp)
  have H2 := H X₂ (by simp)
  have H3 := H X₃ (by simp)
  have e2 : X₂ = 2 ^ (a + 2) * X₀ + (2 ^ (a + 1) + 1) := by
    rw [hX₂, hX₁, pow_succ 2 (a + 1)]; ring
  have e3 : X₃ = 2 ^ (a + b + 2) * X₁ + (2 ^ (b + 1) + 1) := by
    rw [hX₃, hX₂, show a + b + 2 = (b + 1) + (a + 1) by omega, pow_add]; ring
  have f2 : ∀ t, t ∣ X₀ → t ∣ X₂ → t ∣ 2 ^ (a + 1) + 1 := fun t h h' =>
    (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).1 (e2 ▸ h')
  have f3 : ∀ t, t ∣ X₁ → t ∣ X₃ → t ∣ 2 ^ (b + 1) + 1 := fun t h h' =>
    (Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).1 (e3 ▸ h')
  have n1 : ∀ t, 1 < t → t ∣ X₀ → ¬ t ∣ X₁ := fun t ht h => by
    have := not_dvd_succ t X₀ 1 ht h; rwa [pow_one] at this
  have n2 : ∀ t, 1 < t → t ∣ X₁ → ¬ t ∣ X₂ := fun t ht h => not_dvd_succ t X₁ _ ht h
  have n3 : ∀ t, 1 < t → t ∣ X₂ → ¬ t ∣ X₃ := fun t ht h => not_dvd_succ t X₂ _ ht h
  by_cases hc0 : c ∣ X₀
  · have hr1 : r ∣ X₁ := H1.resolve_left (n1 c hc hc0)
    have hc2 : c ∣ X₂ := H2.resolve_right (n2 r hr hr1)
    have hr3 : r ∣ X₃ := H3.resolve_left (n3 c hc hc2)
    exact Or.inl ⟨f2 c hc0 hc2, f3 r hr1 hr3⟩
  · have hr0 : r ∣ X₀ := H0.resolve_left hc0
    have hc1 : c ∣ X₁ := H1.resolve_right (n1 r hr hr0)
    have hr2 : r ∣ X₂ := H2.resolve_left (n2 c hc hc1)
    have hc3 : c ∣ X₃ := H3.resolve_right (n3 r hr hr2)
    exact Or.inr ⟨f2 r hr0 hr2, f3 c hc1 hc3⟩

/-- **Two disjoint edges.**  Both edges switch at every digit `1`, so for each alignment one of
its two phases must admit a common `j` with `2^j ≡ -1`. -/
theorem pair_core (c₁ r₁ c₂ r₂ X₀ a b : ℕ) (hc1 : 1 < c₁) (hr1 : 1 < r₁) (hc2 : 1 < c₂)
    (hr2 : 1 < r₂)
    (hal1 : (∀ j, ¬ (c₁ ∣ 2 ^ j + 1 ∧ c₂ ∣ 2 ^ j + 1)) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1))
    (hal2 : (∀ j, ¬ (c₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1)) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ c₂ ∣ 2 ^ j + 1))
    (H : ∀ X ∈ [X₀, 2 * X₀ + 1, 2 ^ (a + 1) * (2 * X₀ + 1) + 1,
      2 ^ (b + 1) * (2 ^ (a + 1) * (2 * X₀ + 1) + 1) + 1],
      (c₁ ∣ X ∨ r₁ ∣ X) ∧ (c₂ ∣ X ∨ r₂ ∣ X)) : False := by
  rcases phase c₁ r₁ X₀ a b hc1 hr1 (fun X hX => (H X hX).1) with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;>
  rcases phase c₂ r₂ X₀ a b hc2 hr2 (fun X hX => (H X hX).2) with ⟨u2, v2⟩ | ⟨u2, v2⟩
  · rcases hal1 with h | h
    · exact h _ ⟨u1, u2⟩
    · exact h _ ⟨v1, v2⟩
  · rcases hal2 with h | h
    · exact h _ ⟨u1, u2⟩
    · exact h _ ⟨v1, v2⟩
  · rcases hal2 with h | h
    · exact h _ ⟨v1, v2⟩
    · exact h _ ⟨u1, u2⟩
  · rcases hal1 with h | h
    · exact h _ ⟨v1, v2⟩
    · exact h _ ⟨u1, u2⟩

/-- Three digits `1` after any threshold: four late `p` values in the shape of `star_core`. -/
theorem four_late (N₁ : ℕ) : ∃ M X₀ a b, N₁ ≤ M ∧ X₀ = pN M ∧
    (∀ X ∈ [X₀, 2 * X₀ + 1, 2 ^ (a + 1) * (2 * X₀ + 1) + 1,
      2 ^ (b + 1) * (2 ^ (a + 1) * (2 * X₀ + 1) + 1) + 1], ∃ K, M ≤ K ∧ X = pN K) := by
  obtain ⟨Na, hNa, hda⟩ := RigidRatio.exists_one_digit irrational_sqrt_two N₁
  have hua := digit_one_iff Na hda
  obtain ⟨Nb, hab, hub, a, hpb⟩ := next_one Na
  obtain ⟨Nc, hbc, huc, b, hpc⟩ := next_one Nb
  have p1 := pN_succ_of_half Na hua
  have p2 : pN (Nb + 1) = 2 ^ (a + 1) * (2 * pN Na + 1) + 1 := by
    rw [pN_succ_of_half Nb hub, hpb, p1, pow_succ]; ring
  have p3 : pN (Nc + 1) = 2 ^ (b + 1) * pN (Nb + 1) + 1 := by
    rw [pN_succ_of_half Nc huc, hpc, pow_succ]; ring
  refine ⟨Na, pN Na, a, b, hNa, rfl, fun X hX => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact ⟨Na, le_rfl, rfl⟩
  · exact ⟨Na + 1, by omega, p1.symm⟩
  · exact ⟨Nb + 1, by omega, p2.symm⟩
  · exact ⟨Nc + 1, by omega, by rw [p3, p2]⟩

/-- An admissible numerator coprime to a late core gives a slow unit there. -/
theorem late_coprime_slow (m s A : ℕ) (hs : 0 < s) (hA : A &&& (A >>> 1) = 0)
    (l : 2 * A ^ 2 < (2 ^ m * s) ^ 2) (u : 16 * (2 ^ m * s) ^ 2 < 2 * (4 * A + 3) ^ 2) :
    ∃ N₁, ∀ N, N₁ ≤ N → Nat.Coprime s (q N) → SlowUnit (q N) (N - e N + m + 1) := by
  set t := m + 2 + s + 4
  refine ⟨max 4 (2 * t), fun N hN hco => ?_⟩
  have h4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have ht : 2 * t ≤ N := le_trans (le_max_right _ _) hN
  have hbig : 2 ^ t ≤ q N := by
    have hl := ell_half N h4
    have hm := (mantissa N h4).1
    have : 2 ^ t ≤ 2 ^ (N - e N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs' : s < 2 ^ s := Nat.lt_two_pow_self
  have a : 2 ^ (m + 2) * s ≤ q N :=
    calc 2 ^ (m + 2) * s ≤ 2 ^ (m + 2) * 2 ^ s := Nat.mul_le_mul_left _ hs'.le
      _ = 2 ^ (m + 2 + s) := by rw [← pow_add]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q N := hbig
  have b : 16 ≤ q N :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q N := hbig
  obtain ⟨ml, mh⟩ := margins_of_sq _ _ l u
  push_cast at ml mh
  exact approx_slow_gen N m s A hs hA (by exact_mod_cast ml) (by exact_mod_cast mh) a b hco

/-- A prime product sharing a factor with `q N` has a factor dividing `p N`. -/
theorem split_dvd (N c r : ℕ) (hc : c.Prime) (hr : r.Prime) (h : ¬ Nat.Coprime (c * r) (q N)) :
    c ∣ pN N ∨ r ∣ pN N := by
  have hq : ∀ t, t ∣ q N → t ∣ pN N := fun t h => by
    rw [pN_eq N]; exact dvd_mul_of_dvd_right h _
  by_contra hn
  push Not at hn
  exact h (Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hc).2 fun h' => hn.1 (hq c h'))
    ((Nat.Prime.coprime_iff_not_dvd hr).2 fun h' => hn.2 (hq r h')))

/-- **Infinitely many slow cuts from two disjoint admissible semiprimes in general position.** -/
theorem slow_infinitely_pair (m c₁ r₁ c₂ r₂ A₁ A₂ : ℕ) (hc1 : c₁.Prime) (hr1 : r₁.Prime)
    (hc2 : c₂.Prime) (hr2 : r₂.Prime)
    (hal1 : (∀ j, ¬ (c₁ ∣ 2 ^ j + 1 ∧ c₂ ∣ 2 ^ j + 1)) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1))
    (hal2 : (∀ j, ¬ (c₁ ∣ 2 ^ j + 1 ∧ r₂ ∣ 2 ^ j + 1)) ∨ ∀ j, ¬ (r₁ ∣ 2 ^ j + 1 ∧ c₂ ∣ 2 ^ j + 1))
    (hA1 : A₁ &&& (A₁ >>> 1) = 0) (hA2 : A₂ &&& (A₂ >>> 1) = 0)
    (l1 : 2 * A₁ ^ 2 < (2 ^ m * (c₁ * r₁)) ^ 2)
    (u1 : 16 * (2 ^ m * (c₁ * r₁)) ^ 2 < 2 * (4 * A₁ + 3) ^ 2)
    (l2 : 2 * A₂ ^ 2 < (2 ^ m * (c₂ * r₂)) ^ 2)
    (u2 : 16 * (2 ^ m * (c₂ * r₂)) ^ 2 < 2 * (4 * A₂ + 3) ^ 2) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + m + 1) := by
  obtain ⟨M1, hM1⟩ := late_coprime_slow m _ A₁ (Nat.mul_pos hc1.pos hr1.pos) hA1 l1 u1
  obtain ⟨M2, hM2⟩ := late_coprime_slow m _ A₂ (Nat.mul_pos hc2.pos hr2.pos) hA2 l2 u2
  by_contra hcon
  push Not at hcon
  obtain ⟨M, X₀, a, b, hM, -, hX⟩ := four_late (max N₀ (max M1 M2))
  refine pair_core c₁ r₁ c₂ r₂ X₀ a b hc1.one_lt hr1.one_lt hc2.one_lt hr2.one_lt hal1 hal2
    fun X hXm => ?_
  obtain ⟨K, hK, rfl⟩ := hX X hXm
  have h0 : N₀ ≤ K := le_trans (le_trans (le_max_left _ _) hM) hK
  have h1 : M1 ≤ K := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM) hK
  have h2 : M2 ≤ K := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM) hK
  exact ⟨split_dvd K c₁ r₁ hc1 hr1 fun hco => hcon K h0 (hM1 K h1 hco),
    split_dvd K c₂ r₂ hc2 hr2 fun hco => hcon K h0 (hM2 K h2 hco)⟩

/-- `2^j ≢ -1 (mod t)` for all `j`, from one period of residues. -/
theorem no_neg_mod (t n : ℕ) (hn : 0 < n) (h : 2 ^ n % t = 1)
    (hall : ∀ i < n, (2 ^ i + 1) % t ≠ 0) (j : ℕ) : ¬ t ∣ 2 ^ j + 1 := by
  intro hd
  have ht : 1 < t := by
    rcases t with _ | _ | t
    · simp at h; omega
    · rw [Nat.mod_one] at h; omega
    · omega
  have key : 2 ^ j % t = 2 ^ (j % n) % t := by
    conv_lhs => rw [← Nat.div_add_mod j n, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h, one_pow, Nat.mod_eq_of_lt ht, one_mul, Nat.mod_mod]
  apply hall (j % n) (Nat.mod_lt _ hn)
  rw [Nat.add_mod, ← key, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hd

/-- Joint divisibility by coprime `t₁, t₂` is divisibility by `t₁ t₂`. -/
theorem no_joint (t₁ t₂ : ℕ) (hco : Nat.Coprime t₁ t₂) (h : ∀ j, ¬ t₁ * t₂ ∣ 2 ^ j + 1) (j : ℕ) :
    ¬ (t₁ ∣ 2 ^ j + 1 ∧ t₂ ∣ 2 ^ j + 1) := fun ⟨h1, h2⟩ =>
  h j (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco h1 h2)

/-- **Witness, every prime of even order.**  At `m = 16`: `377 = 13 · 29` and `7617 = 3 · 2539`
(`v₂` of the orders `2, 2, 1, 1`); alignments fail through `3 · 13` and `29 · 3`. -/
theorem pair16 (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + 16 + 1) :=
  slow_infinitely_pair 16 13 29 3 2539 17470538 352979016 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (Or.inl (no_joint 13 3 (by norm_num) (no_neg_mod 39 12 (by norm_num) (by norm_num)
      (by decide))))
    (Or.inr (no_joint 29 3 (by norm_num) (no_neg_mod 87 28 (by norm_num) (by norm_num)
      (by decide))))
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) N₀

/-! ### Every cut from two large admissible primes: a `q`-free reduction of the crux -/

/-- **Two admissible primes with product above `q` serve every core of that size.**  Both cannot
divide `q`. -/
theorem slow_of_prime_pair (N m s₁ s₂ A₁ A₂ : ℕ) (hp1 : s₁.Prime) (hp2 : s₂.Prime) (hne : s₁ ≠ s₂)
    (hprod : q N < s₁ * s₂) (hz1 : 2 ^ (m + 2) * s₁ ≤ q N) (hz2 : 2 ^ (m + 2) * s₂ ≤ q N)
    (h16 : 16 ≤ q N) (hA1 : A₁ &&& (A₁ >>> 1) = 0) (hA2 : A₂ &&& (A₂ >>> 1) = 0)
    (l1 : 2 * A₁ ^ 2 < (2 ^ m * s₁) ^ 2) (u1 : 16 * (2 ^ m * s₁) ^ 2 < 2 * (4 * A₁ + 3) ^ 2)
    (l2 : 2 * A₂ ^ 2 < (2 ^ m * s₂) ^ 2) (u2 : 16 * (2 ^ m * s₂) ^ 2 < 2 * (4 * A₂ + 3) ^ 2) :
    SlowUnit (q N) (N - e N + m + 1) := by
  have go : ∀ s A, s.Prime → A &&& (A >>> 1) = 0 → 2 * A ^ 2 < (2 ^ m * s) ^ 2 →
      16 * (2 ^ m * s) ^ 2 < 2 * (4 * A + 3) ^ 2 → 2 ^ (m + 2) * s ≤ q N → Nat.Coprime s (q N) →
      SlowUnit (q N) (N - e N + m + 1) := by
    intro s A hp hA l u hz hco
    obtain ⟨ml, mh⟩ := margins_of_sq _ _ l u
    push_cast at ml mh
    exact approx_slow_gen N m s A hp.pos hA (by exact_mod_cast ml) (by exact_mod_cast mh) hz h16 hco
  by_cases c1 : Nat.Coprime s₁ (q N)
  · exact go s₁ A₁ hp1 hA1 l1 u1 hz1 c1
  by_cases c2 : Nat.Coprime s₂ (q N)
  · exact go s₂ A₂ hp2 hA2 l2 u2 hz2 c2
  exfalso
  have d1 := (Nat.Prime.dvd_iff_not_coprime hp1).2 c1
  have d2 := (Nat.Prime.dvd_iff_not_coprime hp2).2 c2
  have hd := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp1 hp2).2 hne) d1 d2
  have := Nat.le_of_dvd (q_pos N) hd
  omega

/-- **Admissible prime pairs at every scale** (open).  For every large `L` some gap `m ≥ δ L` has
two distinct admissible primes `s₁, s₂` with `2^(m+2) s_i ≤ 2^L` and `s₁ s₂ > 2^(L+1)`.  No Newton
cut and no core appear: a statement about primes in the fibbinary Bohr set alone. -/
def PrimePairs (δ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ m s₁ s₂ A₁ A₂ : ℕ, δ * (L : ℝ) ≤ m ∧ s₁.Prime ∧ s₂.Prime ∧ s₁ ≠ s₂ ∧
    2 ^ (L + 1) < s₁ * s₂ ∧ 2 ^ (m + 2) * s₁ ≤ 2 ^ L ∧ 2 ^ (m + 2) * s₂ ≤ 2 ^ L ∧
    A₁ &&& (A₁ >>> 1) = 0 ∧ A₂ &&& (A₂ >>> 1) = 0 ∧
    2 * A₁ ^ 2 < (2 ^ m * s₁) ^ 2 ∧ 16 * (2 ^ m * s₁) ^ 2 < 2 * (4 * A₁ + 3) ^ 2 ∧
    2 * A₂ ^ 2 < (2 ^ m * s₂) ^ 2 ∧ 16 * (2 ^ m * s₂) ^ 2 < 2 * (4 * A₂ + 3) ^ 2

/-- **Every late cut is slow** under `PrimePairs δ`, at length `ℓ + δ ℓ`. -/
theorem slow_late_of_primePairs (δ : ℝ) (h : PrimePairs δ) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) ⌊(1 + δ) * ((N - e N : ℕ) : ℝ)⌋₊ := by
  obtain ⟨L₀, hL⟩ := h
  refine ⟨max 8 (2 * L₀), fun N hN => ?_⟩
  have h8 : 8 ≤ N := le_trans (le_max_left _ _) hN
  have h2L : 2 * L₀ ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set ℓ := N - e N with hℓ
  obtain ⟨m, s₁, s₂, A₁, A₂, hm, hp1, hp2, hne, hprod, hz1, hz2, hA1, hA2, l1, u1, l2, u2⟩ :=
    hL ℓ (by omega)
  obtain ⟨mlo, mhi⟩ := mantissa N (by omega)
  rw [← hℓ] at mlo mhi
  have hlo : 2 ^ ℓ < q N := by omega
  have hhi : q N < 2 ^ (ℓ + 1) := by
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
    have : (q N : ℝ) < 2 ^ (ℓ + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast this
  have h16 : 16 ≤ q N := by
    have : 2 ^ 4 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs := slow_of_prime_pair N m s₁ s₂ A₁ A₂ hp1 hp2 hne (by omega) (by omega) (by omega) h16
    hA1 hA2 l1 u1 l2 u2
  refine slowUnit_mono hs (Nat.floor_le_of_le ?_)
  push_cast
  have : δ * (ℓ : ℝ) ≤ m := hm
  linarith

/-- **The all-phase test fails at every late cut** under Ridout and `PrimePairs δ`. -/
theorem failsLate_of_primePairs (hR : PairWindow.RidoutDyadic) (δ : ℝ) (hδ : 0 < δ)
    (h : PrimePairs δ) : AllPhaseFailsLate :=
  AllPhaseRidout.failsLate_of_ridout hR δ hδ (slow_late_of_primePairs δ h)

/-! ### Rough numerators: the pigeonhole on size needs no primes -/

/-- **Size pigeonhole.**  Pairwise coprime numbers whose prime factors all reach `2^w` cannot all
share a factor with `Q < 2^(w · #S)`: the chosen primes are distinct and their product divides
`Q`. -/
theorem coprime_of_rough (Q w : ℕ) (S : Finset ℕ) (hQ : 0 < Q)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b)
    (hrough : ∀ s ∈ S, ∀ p, p.Prime → p ∣ s → 2 ^ w ≤ p) (hsize : Q < 2 ^ (w * S.card)) :
    ∃ s ∈ S, Nat.Coprime s Q := by
  by_contra hcon
  push Not at hcon
  set f : ℕ → ℕ := fun s => (Nat.gcd s Q).minFac
  have hg : ∀ s ∈ S, Nat.gcd s Q ≠ 1 := fun s hs => hcon s hs
  have hfp : ∀ s ∈ S, (f s).Prime := fun s hs => Nat.minFac_prime (hg s hs)
  have hfs : ∀ s ∈ S, f s ∣ s := fun s hs => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hfQ : ∀ s ∈ S, f s ∣ Q := fun s hs => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    by_contra hne
    have hc := hpair a ha b hb hne
    have h1 : f a ∣ Nat.gcd a b := Nat.dvd_gcd (hfs a ha) (hab ▸ hfs b hb)
    rw [hc] at h1
    exact (hfp a ha).one_lt.ne' (Nat.dvd_one.1 h1)
  have hdvd : ∏ x ∈ S.image f, x ∣ Q :=
    Finset.prod_primes_dvd Q (fun a ha => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact (hfp s hs).prime)
      (fun a ha => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact hfQ s hs)
  rw [Finset.prod_image hinj] at hdvd
  have hle := Nat.le_of_dvd hQ hdvd
  have hlow : 2 ^ (w * S.card) ≤ ∏ s ∈ S, f s := by
    rw [pow_mul]
    have := Finset.pow_card_le_prod S f (2 ^ w) (fun s hs => hrough s hs _ (hfp s hs) (hfs s hs))
    simpa using this
  omega

/-- **Every core of a size from a rough family.**  Pairwise coprime admissible numerators, all of
whose prime factors reach `2^w`, with `q N < 2^(w · #S)`, give a slow unit at the cut. -/
theorem slow_of_rough (N m w : ℕ) (S : Finset ℕ) (A : ℕ → ℕ)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b)
    (hrough : ∀ s ∈ S, ∀ p, p.Prime → p ∣ s → 2 ^ w ≤ p) (hsize : q N < 2 ^ (w * S.card))
    (hadm : ∀ s ∈ S, 0 < s ∧ 2 ^ (m + 2) * s ≤ q N ∧ A s &&& (A s >>> 1) = 0 ∧
      2 * A s ^ 2 < (2 ^ m * s) ^ 2 ∧ 16 * (2 ^ m * s) ^ 2 < 2 * (4 * A s + 3) ^ 2)
    (h16 : 16 ≤ q N) : SlowUnit (q N) (N - e N + m + 1) := by
  obtain ⟨s, hs, hco⟩ := coprime_of_rough (q N) w S (q_pos N) hpair hrough hsize
  obtain ⟨h0, hz, hA, l, u⟩ := hadm s hs
  obtain ⟨ml, mh⟩ := margins_of_sq _ _ l u
  push_cast at ml mh
  exact approx_slow_gen N m s (A s) h0 hA (by exact_mod_cast ml) (by exact_mod_cast mh) hz h16 hco

/-- **Rough admissible families at every scale** (open; implied in shape by `PrimePairs`, with
`S` two primes).  For every large `L`, a gap `m ≥ δ L` and pairwise coprime admissible numerators
below `2^L / 2^(m+2)` whose prime factors all reach `2^w`, with `L + 1 ≤ w · #S`. -/
def RoughFamilies (δ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ (m w : ℕ) (S : Finset ℕ) (A : ℕ → ℕ), δ * (L : ℝ) ≤ m ∧
    L + 1 ≤ w * S.card ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b) ∧
    (∀ s ∈ S, ∀ p, p.Prime → p ∣ s → 2 ^ w ≤ p) ∧
    (∀ s ∈ S, 0 < s ∧ 2 ^ (m + 2) * s ≤ 2 ^ L ∧ A s &&& (A s >>> 1) = 0 ∧
      2 * A s ^ 2 < (2 ^ m * s) ^ 2 ∧ 16 * (2 ^ m * s) ^ 2 < 2 * (4 * A s + 3) ^ 2)

/-- **The all-phase test fails at every late cut** under Ridout and `RoughFamilies δ`. -/
theorem failsLate_of_rough (hR : PairWindow.RidoutDyadic) (δ : ℝ) (hδ : 0 < δ)
    (h : RoughFamilies δ) : AllPhaseFailsLate := by
  refine AllPhaseRidout.failsLate_of_ridout hR δ hδ ?_
  obtain ⟨L₀, hL⟩ := h
  refine ⟨max 8 (2 * L₀), fun N hN => ?_⟩
  have h8 : 8 ≤ N := le_trans (le_max_left _ _) hN
  have h2L : 2 * L₀ ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set ℓ := N - e N with hℓ
  obtain ⟨m, w, S, A, hm, hw, hpair, hrough, hadm⟩ := hL ℓ (by omega)
  obtain ⟨mlo, mhi⟩ := mantissa N (by omega)
  rw [← hℓ] at mlo mhi
  have hlo : 2 ^ ℓ < q N := by omega
  have hhi : q N < 2 ^ (ℓ + 1) := by
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
    have : (q N : ℝ) < 2 ^ (ℓ + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast this
  have h16 : 16 ≤ q N := by
    have : 2 ^ 4 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsz : q N < 2 ^ (w * S.card) :=
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) hw)
  have hs := slow_of_rough N m w S A hpair hrough hsz (fun s hs => by
    obtain ⟨a, b, c, d, f⟩ := hadm s hs; exact ⟨a, by omega, c, d, f⟩) h16
  refine slowUnit_mono hs (Nat.floor_le_of_le ?_)
  push_cast
  have : δ * (ℓ : ℝ) ≤ m := hm
  linarith

end NormalNumbers.SqrtTwoRoutes.AllPhaseStar
