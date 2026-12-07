/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEscape
import NormalNumbers.PadicValNatBridge

/-!
# A badly approximable five-bit escape that stays away from every fixed-cofactor dyadic grid

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Diophantine controls").

**`cofactor_escape_00011`** (and `_11100`): one real `x` with
* `x` badly approximable and irrational;
* for EVERY fixed `K ≥ 1` a constant `c_K > 0` with `c_K ≤ |K 2^u x − P|` for all `u` and all
  integers `P`, i.e. the doubling orbit of `K x` stays `c_K` away from the integers;
* no `00011` (resp. `11100`) in any of `x, 3x, 5x, 7x`.

The constants depend on `K` (`c_K` is explicit in `zpt_cofactor`); there is no uniform estimate.

Construction.  `zpt_far` is the generic
farther-child construction for any family of threat sets `T j` whose points are more than
`3 b^(−j)` apart.  Even depths take the rationals with `4 q^2 < b^j`.  Odd depths `j = 2i + 1`
take the grid `P / (K 2^v)` with `4 K 2^v < b^j` for the single cofactor `K = 1 + v₂(i + 1)`.
Grids at one depth are nested in `v`, so their spacing is that of the finest.  Every `K` recurs
within `2^K` odd depths (`kappa_hits`), which bounds the overshoot.

Scope.  Not claimed: every form of the Subspace theorem (cofactors here are fixed, not growing
like `2^r − 1`), or anything about the actual `√2` streams.  Pure dyadic bounds in the four streams
hold for every selector already (each block has a `0` and a `1`); the content here is the
simultaneous all-fixed-`K` statement, which covers `K = 8191 · 3360`, the cofactor of the Ridout
obstruction to the lacunary control.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadEscapeK

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl SchmidtGames

/-! ## Generic farther-child construction for a threat family -/

section Generic

variable (b : ℕ) (T : ℕ → Set ℝ)

/-- A threat point in `[a − b^(−j), a + 2 b^(−j)]`, left of `a + b^(−j)/2`. -/
def Threat (j : ℕ) (a : ℝ) : Prop :=
  ∃ r ∈ T j, a - 1 / (b : ℝ) ^ j ≤ r ∧ r ≤ a + 2 / (b : ℝ) ^ j ∧ r < a + 1 / (2 * (b : ℝ) ^ j)

open Classical in
/-- Left endpoints of the chosen intervals. -/
noncomputable def lo : ℕ → ℝ
  | 0 => 0
  | j + 1 => lo j + if Threat b T j (lo j) then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0

/-- Increment at level `j`. -/
noncomputable def inc (j : ℕ) : ℝ := lo b T (j + 1) - lo b T j

open Classical in
theorem inc_eq (j : ℕ) :
    inc b T j = if Threat b T j (lo b T j) then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0 := by
  unfold inc; rw [lo]; ring

/-- The constructed normalized point. -/
noncomputable def zpt : ℝ := ∑' i, inc b T i

variable {b T}

theorem inc_nonneg (hb : 4 ≤ b) (j : ℕ) : 0 ≤ inc b T j := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  rw [inc_eq]; split_ifs
  · apply div_nonneg <;> [linarith; positivity]
  · rfl

theorem inc_le (hb : 4 ≤ b) (j : ℕ) : inc b T j ≤ ((b : ℝ) - 1) / b * (1 / b) ^ j := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have e : ((b : ℝ) - 1) / b * (1 / b) ^ j = ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
    rw [one_div_pow, pow_succ]; field_simp
  rw [e, inc_eq]; split_ifs
  · rfl
  · apply div_nonneg <;> [linarith; positivity]

theorem summable_inc (hb : 4 ≤ b) : Summable (inc b T) := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Summable.of_nonneg_of_le (inc_nonneg hb) (inc_le hb) ?_
  apply Summable.mul_left
  apply summable_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by linarith)]; linarith

theorem lo_eq_sum (j : ℕ) : lo b T j = ∑ i ∈ Finset.range j, inc b T i := by
  unfold inc
  rw [Finset.sum_range_sub (fun i => lo b T i)]
  simp [lo]

theorem zpt_bounds (hb : 4 ≤ b) (j : ℕ) :
    lo b T j ≤ zpt b T ∧ zpt b T ≤ lo b T j + 1 / (b : ℝ) ^ j := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := (summable_inc (T := T) hb).sum_add_tsum_nat_add j
  have hsj : Summable (fun i => inc b T (i + j)) := (summable_nat_add_iff j).2 (summable_inc hb)
  have hz : zpt b T = lo b T j + ∑' i, inc b T (i + j) := by
    unfold zpt; rw [← hs, lo_eq_sum]
  have hr : (1 / (b : ℝ)) < 1 := by rw [div_lt_one hb0]; linarith
  have hgeom : ∑' i : ℕ, ((b : ℝ) - 1) / b * (1 / b) ^ (i + j) = 1 / (b : ℝ) ^ j := by
    have : (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ (i + j))
        = fun i => (((b : ℝ) - 1) / b * (1 / b) ^ j) * (1 / b) ^ i := by
      funext i; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [one_div_pow]; field_simp
  have hsum_le : ∑' i, inc b T (i + j) ≤ 1 / (b : ℝ) ^ j := by
    rw [← hgeom]
    refine Summable.tsum_le_tsum (fun i => inc_le hb _) hsj ?_
    have : Summable (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    exact (summable_nat_add_iff j).2 this
  have hnn : 0 ≤ ∑' i, inc b T (i + j) := tsum_nonneg fun i => inc_nonneg hb _
  constructor <;> linarith

/-- **Generic dodge**: if threats at depth `j` are more than `3 b^(−j)` apart, the point is at
distance at least `b^(−j)/4` from every threat at depth `j`. -/
theorem zpt_far (hb : 4 ≤ b)
    (hsep : ∀ j, ∀ r ∈ T j, ∀ r' ∈ T j, r ≠ r' → 3 / (b : ℝ) ^ j < |r - r'|)
    (j : ℕ) {r : ℝ} (hr : r ∈ T j) : 1 / (4 * (b : ℝ) ^ j) ≤ |zpt b T - r| := by
  classical
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set ℓ := 1 / (b : ℝ) ^ j with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hgoal : 1 / (4 * (b : ℝ) ^ j) = ℓ / 4 := by rw [hℓ]; field_simp
  rw [hgoal]
  set a := lo b T j with ha
  obtain ⟨hz1, hz2⟩ := zpt_bounds (T := T) hb j
  obtain ⟨hz3, hz4⟩ := zpt_bounds (T := T) hb (j + 1)
  have hlo : lo b T (j + 1) =
      a + if Threat b T j a then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0 := by
    rw [lo]
  have hstep : (1 : ℝ) / (b : ℝ) ^ (j + 1) = ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hbig : ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) = ℓ - ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hℓb : ℓ / b ≤ ℓ / 4 := div_le_div_of_nonneg_left hℓ0.le (by norm_num) hb4
  have hhalf : 1 / (2 * (b : ℝ) ^ j) = ℓ / 2 := by rw [hℓ]; field_simp
  have htwo : 2 / (b : ℝ) ^ j = 2 * ℓ := by rw [hℓ]; ring
  have hthree : 3 / (b : ℝ) ^ j = 3 * ℓ := by rw [hℓ]; ring
  rw [hstep] at hz4
  by_cases h1 : r < a - ℓ
  · rw [abs_of_pos (by linarith)]; linarith
  by_cases h2 : a + 2 * ℓ < r
  · rw [abs_of_neg (by linarith)]; linarith
  push Not at h1 h2
  by_cases h3 : r < a + ℓ / 2
  · have hT : Threat b T j a := ⟨r, hr, by rw [← hℓ]; exact h1,
      by rw [htwo]; exact h2, by rw [hhalf]; exact h3⟩
    rw [if_pos hT, hbig] at hlo
    rw [abs_of_pos (by linarith)]; linarith
  · push Not at h3
    have hT : ¬ Threat b T j a := by
      rintro ⟨r', hr', h1', h2', h3'⟩
      rw [← hℓ] at h1'; rw [htwo] at h2'; rw [hhalf] at h3'
      have hne : r ≠ r' := by intro h; linarith
      have := hsep j r hr r' hr' hne
      rw [hthree] at this
      have : |r - r'| ≤ 3 * ℓ := by rw [abs_le]; constructor <;> linarith
      linarith
    rw [if_neg hT] at hlo
    rw [abs_of_neg (by linarith)]; linarith

end Generic

/-! ## The schedule and the two threat families -/

/-- Cofactor scheduled at odd depth `2 i + 1`. -/
noncomputable def kappa (i : ℕ) : ℕ := padicValNat 2 (i + 1) + 1

/-- **Bounded gaps**: every `K ≥ 1` is scheduled within any `2^K` consecutive indices. -/
theorem kappa_hits {K : ℕ} (hK : 1 ≤ K) (i₀ : ℕ) :
    ∃ i, i₀ ≤ i ∧ i < i₀ + 2 ^ K ∧ kappa i = K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨s, r, hsr, hr⟩ : ∃ s r, 2 ^ (k + 1) * s + r = i₀ + 2 ^ k ∧ r < 2 ^ (k + 1) :=
    ⟨_, _, Nat.div_add_mod (i₀ + 2 ^ k) (2 ^ (k + 1)),
      Nat.mod_lt _ (show 0 < 2 ^ (k + 1) by positivity)⟩
  have hpk : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  set n := 2 ^ k * (2 * s + 1)
  have hn : n = 2 ^ (k + 1) * s + 2 ^ k := by simp only [n]; rw [h2]; ring
  set M := 2 ^ (k + 1) * s
  refine ⟨n - 1, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hn1 : n - 1 + 1 = n := by omega
    unfold kappa
    rw [hn1]
    simp only [n]
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]

/-- Threats: rationals at even depths, the scheduled cofactor grid at odd depths. -/
def threats (b j : ℕ) : Set ℝ :=
  if j % 2 = 0 then {r | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ 4 * q ^ 2 < b ^ j ∧ r = p / q}
  else {r | ∃ (N : ℤ) (v : ℕ), 4 * kappa (j / 2) * 2 ^ v < b ^ j ∧
    r = N / ((kappa (j / 2) : ℝ) * 2 ^ v)}

/-- Two points of one cofactor grid are at least `1/(K 2^v')` apart, `v ≤ v'`. -/
theorem grid_sep {K v v' : ℕ} (hK : 0 < K) (hv : v ≤ v') {N N' : ℤ}
    (hne : (N : ℝ) / (K * 2 ^ v) ≠ N' / (K * 2 ^ v')) :
    1 / ((K : ℝ) * 2 ^ v') ≤ |(N : ℝ) / (K * 2 ^ v) - N' / (K * 2 ^ v')| := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have e : (N : ℝ) / (K * 2 ^ v) = ((N * 2 ^ (v' - v) : ℤ) : ℝ) / (K * 2 ^ v') := by
    push_cast
    rw [show v' = v + (v' - v) by omega, pow_add, show v + (v' - v) - v = v' - v by omega]
    field_simp
  rw [e] at hne ⊢
  have heq : ((N * 2 ^ (v' - v) : ℤ) : ℝ) / (K * 2 ^ v') - N' / (K * 2 ^ v')
      = ((N * 2 ^ (v' - v) - N' : ℤ) : ℝ) / (K * 2 ^ v') := by push_cast; ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < K * 2 ^ v')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hz : N * 2 ^ (v' - v) - N' ≠ 0 := by
    intro h; apply hne
    have : ((N * 2 ^ (v' - v) - N' : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this ⊢
    rw [show (N : ℝ) * 2 ^ (v' - v) = N' by linarith]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz

theorem threats_sep {b : ℕ} (hb : 4 ≤ b) :
    ∀ j, ∀ r ∈ threats b j, ∀ r' ∈ threats b j, r ≠ r' → 3 / (b : ℝ) ^ j < |r - r'| := by
  intro j r hr r' hr' hne
  have hbj : (0 : ℝ) < (b : ℝ) ^ j := by have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
                                         positivity
  unfold threats at hr hr'
  split_ifs at hr hr' with hj
  · obtain ⟨p, q, hq, hlt, rfl⟩ := hr
    obtain ⟨p', q', hq', hlt', rfl⟩ := hr'
    have hsep := CantorBadNormal.sep_rat hq hq' hne
    have hqq : 4 * (q * q') < b ^ j := by
      have : (4 * (q * q')) ^ 2 < (b ^ j) ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have hqq' : (4 : ℝ) * (q * q') < (b : ℝ) ^ j := by exact_mod_cast hqq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
    have : 3 / (b : ℝ) ^ j < 1 / ((q : ℝ) * q') := by
      rw [div_lt_div_iff₀ hbj (by positivity)]; linarith
    linarith
  · obtain ⟨N, v, hlt, rfl⟩ := hr
    obtain ⟨N', v', hlt', rfl⟩ := hr'
    set K := kappa (j / 2)
    have hK : 0 < K := by simp [K, kappa]
    have key : ∀ {v v' : ℕ} {N N' : ℤ}, v ≤ v' → 4 * K * 2 ^ v' < b ^ j →
        (N : ℝ) / (K * 2 ^ v) ≠ N' / (K * 2 ^ v') →
        3 / (b : ℝ) ^ j < |(N : ℝ) / (K * 2 ^ v) - N' / (K * 2 ^ v')| := by
      intro v v' N N' hv hl hn
      have hs := grid_sep hK hv hn
      have hl' : (4 : ℝ) * K * 2 ^ v' < (b : ℝ) ^ j := by exact_mod_cast hl
      have : 3 / (b : ℝ) ^ j < 1 / ((K : ℝ) * 2 ^ v') := by
        rw [div_lt_div_iff₀ hbj (by positivity)]; linarith
      linarith
    rcases le_total v v' with h | h
    · exact key h hlt' hne
    · rw [abs_sub_comm]; exact key h hlt hne.symm

/-! ## The point and its estimates -/

/-- The constructed normalized point. -/
noncomputable def z (b : ℕ) : ℝ := zpt b (threats b)

/-- **Badly approximable**, with `|z − p/q| ≥ 1/(16 b² q²)`. -/
theorem z_far {b : ℕ} (hb : 4 ≤ b) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    1 / (16 * (b : ℝ) ^ 2 * q ^ 2) ≤ |z b - p / q| := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set n := 4 * q ^ 2
  have hn0 : n ≠ 0 := by positivity
  set J := Nat.log b n + 1
  have hlt : n < b ^ J := Nat.lt_pow_succ_log_self (by omega) n
  have hle : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn0
  set j := 2 * ((J + 1) / 2)
  have hjJ : J ≤ j := by omega
  have hjJ' : j ≤ Nat.log b n + 2 := by omega
  have hmem : (p : ℝ) / q ∈ threats b j := by
    unfold threats
    rw [if_pos (by omega)]
    exact ⟨p, q, hq, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hjJ), rfl⟩
  refine le_trans ?_ (zpt_far hb (threats_sep hb) j hmem)
  have h1 : (b : ℝ) ^ j ≤ b ^ 2 * (4 * q ^ 2) := by
    have e : (b : ℝ) ^ j ≤ (b : ℝ) ^ (Nat.log b n + 2) :=
      pow_le_pow_right₀ (by linarith) hjJ'
    have h' : (b : ℝ) ^ Nat.log b n ≤ 4 * (q : ℝ) ^ 2 := by
      have : ((b ^ Nat.log b n : ℕ) : ℝ) ≤ ((4 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this; exact this
    calc (b : ℝ) ^ j ≤ (b : ℝ) ^ (Nat.log b n + 2) := e
      _ = b ^ 2 * b ^ Nat.log b n := by ring
      _ ≤ b ^ 2 * (4 * q ^ 2) := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem z_bad {b : ℕ} (hb : 4 ≤ b) : z b ∈ Bad := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Set.mem_iUnion.2 ⟨1 / (32 * b ^ 2), Set.mem_iUnion.2 ⟨by positivity, ?_⟩⟩
  intro p q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine lt_of_lt_of_le ?_ (z_far hb p q hq)
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (b : ℝ) ^ 2 * (q : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Every fixed cofactor grid is dodged**: for `K ≥ 1`, `|z − N/(K 2^u)| ≥ c_K / 2^u` with
`c_K = 1/(16 K b^(2^(K+1) + 1))`. -/
theorem zpt_cofactor {b : ℕ} (hb : 4 ≤ b) {K : ℕ} (hK : 1 ≤ K) (u : ℕ) (N : ℤ) :
    1 / (16 * (K : ℝ) * (b : ℝ) ^ (2 ^ (K + 1) + 1)) / 2 ^ u ≤
      |z b - N / ((K : ℝ) * 2 ^ u)| := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set n := 4 * K * 2 ^ u
  have hn0 : n ≠ 0 := by positivity
  set J := Nat.log b n + 1
  have hlt : n < b ^ J := Nat.lt_pow_succ_log_self (by omega) n
  have hle : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn0
  obtain ⟨i, hi1, hi2, hik⟩ := kappa_hits hK (J / 2)
  set j := 2 * i + 1
  have hjJ : J ≤ j := by omega
  have hj2 : j / 2 = i := by omega
  have hjup : j ≤ Nat.log b n + (2 ^ (K + 1) + 1) := by
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega
  have hmem : (N : ℝ) / ((K : ℝ) * 2 ^ u) ∈ threats b j := by
    unfold threats
    rw [if_neg (by omega), hj2, hik]
    exact ⟨N, u, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hjJ), rfl⟩
  refine le_trans ?_ (zpt_far hb (threats_sep hb) j hmem)
  have h1 : (b : ℝ) ^ j ≤ b ^ (2 ^ (K + 1) + 1) * (4 * K * 2 ^ u) := by
    have e : (b : ℝ) ^ j ≤ (b : ℝ) ^ (Nat.log b n + (2 ^ (K + 1) + 1)) :=
      pow_le_pow_right₀ (by linarith) hjup
    have h' : (b : ℝ) ^ Nat.log b n ≤ 4 * K * 2 ^ u := by
      have : ((b ^ Nat.log b n : ℕ) : ℝ) ≤ ((4 * K * 2 ^ u : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this; exact this
    calc (b : ℝ) ^ j ≤ (b : ℝ) ^ (Nat.log b n + (2 ^ (K + 1) + 1)) := e
      _ = b ^ (2 ^ (K + 1) + 1) * b ^ Nat.log b n := by ring
      _ ≤ b ^ (2 ^ (K + 1) + 1) * (4 * K * 2 ^ u) := by gcongr
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hb0 (2 ^ (K + 1) + 1), pow_pos (by norm_num : (0 : ℝ) < 2) u]

/-! ## Transfer to the escape real -/

/-- Cofactor bounds survive a rational affine map `z ↦ (A + D z)/E`. -/
theorem cofactor_affine {w : ℝ}
    (hw : ∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (N : ℤ), c / 2 ^ u ≤ |w - N / ((K : ℝ) * 2 ^ u)|)
    (A D : ℤ) (hD : D ≠ 0) {E : ℕ} (hE : 0 < E) :
    ∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ),
      c ≤ |(K : ℝ) * 2 ^ u * (((A : ℝ) + D * w) / E) - P| := by
  intro K hK
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hDa : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD
  obtain ⟨c, hc, hcw⟩ := hw (K * D.natAbs) (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hDabs : ((D.natAbs : ℕ) : ℝ) = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hD0 : (0 : ℝ) < |(D : ℝ)| := abs_pos.2 hDr
  refine ⟨(K : ℝ) * |(D : ℝ)| * c / E, by positivity, fun u P => ?_⟩
  set N : ℤ := (P * E - K * 2 ^ u * A) * D.sign
  have key := hcw u N
  have hcast : (((K * D.natAbs : ℕ) : ℝ)) * 2 ^ u = K * |(D : ℝ)| * 2 ^ u := by
    push_cast; rw [hDabs]
  rw [hcast] at key
  have hpre : (N : ℝ) / (K * |(D : ℝ)| * 2 ^ u) = (P * E - K * 2 ^ u * A) / (K * 2 ^ u * D) := by
    simp only [N]; push_cast
    rcases lt_trichotomy D 0 with h | h | h
    · have hDr' : (D : ℝ) < 0 := by exact_mod_cast h
      rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg hDr']; push_cast; field_simp
    · exact absurd h hD
    · have hDr' : (0 : ℝ) < D := by exact_mod_cast h
      rw [Int.sign_eq_one_of_pos h, abs_of_pos hDr']; push_cast; field_simp
  rw [hpre] at key
  have hdiff : (K : ℝ) * 2 ^ u * (((A : ℝ) + D * w) / E) - P
      = (K * 2 ^ u * D / E) * (w - (P * E - K * 2 ^ u * A) / (K * 2 ^ u * D)) := by
    field_simp; ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hE0, abs_mul, abs_mul,
    abs_of_pos hK0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ u)]
  have h2u : (0 : ℝ) < 2 ^ u := by positivity
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ K * 2 ^ u * |(D : ℝ)| / E)
  calc (K : ℝ) * |(D : ℝ)| * c / E = K * 2 ^ u * |(D : ℝ)| / E * (c / 2 ^ u) := by
        field_simp
    _ ≤ _ := this

open Classical in
/-- Block sequence: `U'` exactly on the threatened depths. -/
noncomputable def kSel (U U' : ℕ) : ℕ → ℕ :=
  sel (fun k => Threat 8192 (threats 8192) k (lo 8192 (threats 8192) k)) U U'

theorem blockReal_kSel {U U' : ℕ} (_hU : U + 2 ≤ 2 ^ 13) (_hU' : U' + 2 ≤ 2 ^ 13) :
    blockReal 13 (kSel U U') = U / 8191 + ((U' : ℝ) - U) / 8191 * z 8192 := by
  classical
  have hterm : ∀ i, ((kSel U U' i : ℕ) : ℝ) / (2 ^ 13 : ℝ) ^ (i + 1)
      = (U : ℝ) / (2 ^ 13 : ℝ) ^ (i + 1) + ((U' : ℝ) - U) / 8191 * inc 8192 (threats 8192) i := by
    intro i
    rw [inc_eq]
    simp only [kSel, sel]
    split_ifs <;> (push_cast; norm_num; try field_simp; try ring)
  unfold blockReal z zpt
  rw [tsum_congr hterm, Summable.tsum_add (summable_geom_c (by norm_num) _)
    ((summable_inc (by norm_num)).mul_left _), tsum_mul_left, tsum_geom_c (by norm_num)]
  norm_num

/-- **Generic cofactor escape from two return blocks.** -/
theorem cofactor_escape_of_walks {j₀ U U' : ℕ} (hj : j₀ < 3360) (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ 13) (hU' : U' + 2 ≤ 2 ^ 13) {b0 b1 b2 b3 b4 : ℕ}
    (cU : walkOK j₀ U (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true)
    (cU' : walkOK j₀ U' (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true) :
    ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
      (∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ), c ≤ |(K : ℝ) * 2 ^ u * x - P|) ∧
      ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
        ¬ OccursAt 2 ((m : ℝ) * x) [b0, b1, b2, b3, b4] n := by
  classical
  have hB : ∀ k, kSel U U' k + 2 ≤ 2 ^ 13 := fun k => by
    rcases sel_cases (fun k => Threat 8192 (threats 8192) k (lo 8192 (threats 8192) k)) U U' k
      with h | h <;> rw [kSel, h] <;> omega
  have hcB : ∀ k, walkOK j₀ (kSel U U' k) (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true :=
    fun k => by
      rcases sel_cases (fun k => Threat 8192 (threats 8192) k (lo 8192 (threats 8192) k)) U U' k
        with h | h <;> rw [kSel, h] <;> assumption
  have hx : ((j₀ : ℝ) + blockReal 13 (kSel U U')) / 3360
      = (((j₀ * 8191 + U : ℕ) : ℤ) + (((U' : ℤ) - U : ℤ) : ℝ) * z 8192) / ((3360 * 8191 : ℕ) : ℝ) := by
    rw [blockReal_kSel hU hU']; push_cast; field_simp; ring
  have hD : ((U' : ℤ) - U) ≠ 0 := by omega
  have hbad := BadEscape.bad_affine (z_bad (b := 8192) (by norm_num))
    ((j₀ * 8191 + U : ℕ) : ℤ) _ hD (E := 3360 * 8191) (by norm_num)
  have hK := cofactor_affine (w := z 8192)
    (fun K hK => ⟨_, by positivity, fun u N => zpt_cofactor (b := 8192) (by norm_num) hK u N⟩)
    ((j₀ * 8191 + U : ℕ) : ℤ) _ hD (E := 3360 * 8191) (by norm_num)
  rw [← hx] at hbad hK
  exact ⟨_, hbad, BadEscape.irrational_of_bad hbad, hK, avoid_of_blocks hj hB hcB⟩

/-- **One badly approximable `x`, dodging every fixed-cofactor dyadic grid, with no `00011` in
any of `x, 3x, 5x, 7x`.** -/
theorem cofactor_escape_00011 : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    (∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ), c ≤ |(K : ℝ) * 2 ^ u * x - P|) ∧
    ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) [0, 0, 0, 1, 1] n :=
  cofactor_escape_of_walks (j₀ := 959) (U := blkAB) (U' := blkBA) (b0 := 0) (b1 := 0) (b2 := 0)
    (b3 := 1) (b4 := 1) (by norm_num) (by decide) (by decide) (by decide)
    walks_00011.1 walks_00011.2

/-- **The same for `11100`.** -/
theorem cofactor_escape_11100 : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    (∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ), c ≤ |(K : ℝ) * 2 ^ u * x - P|) ∧
    ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) [1, 1, 1, 0, 0] n :=
  cofactor_escape_of_walks (j₀ := 2400) (U := blkAB') (U' := blkBA') (b0 := 1) (b1 := 1)
    (b2 := 1) (b3 := 0) (b4 := 0) (by norm_num) (by decide) (by decide) (by decide)
    walks_11100.1 walks_11100.2

end NormalNumbers.SqrtTwoRoutes.BadEscapeK
