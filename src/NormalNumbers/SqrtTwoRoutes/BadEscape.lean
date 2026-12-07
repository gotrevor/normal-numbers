/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DiophantineControl
import NormalNumbers.CantorBadNormal

/-!
# A badly approximable five-bit escape

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Diophantine controls").

**`bad_escape_00011`**: some badly approximable `x` has no `00011` in any of `x, 3x, 5x, 7x`
(and `bad_escape_11100` for the complement).  Unconditional, elementary.

So the fact that `√2` is badly approximable (periodic continued fraction) cannot by itself
separate `√2` from the five-bit avoiders of `FiveBitEscape`.  The two formal controls built so
far are separated from `√2` by known theorems: the lacunary one by Ridout
(`DiophantineControl.xLac_not_algebraic`), the square-index one by the transcendence of `θ₃`.
This one is not separated by bad approximability.

Construction.  Normalized Cantor points
`z = Σ_i e_i (b − 1)/b^(i+1)` have, at level `j`, a parent `[a, a + b^(−j)]` with two extreme
children of relative length `1/b`.  Rationals with `4 q^2 < b^j` are more than `4 b^(−j)` apart,
so at most one of them lies in the parent enlarged by `b^(−j)` on each side (`Threat`).  Take the
child farther from it (`lo`).  For `j` minimal with `4 q^2 < b^j` this gives
`|z − p/q| ≥ b^(−j)/4 ≥ 1/(16 b q^2)` (`zpt_far`).  The map to the escape real is rational affine
(`bad_affine`).

Scope.  A statement about one constructed real.  Says nothing about the actual `√2` streams, and
does not address Ridout-type (dyadic, exponent `1 + ε`) or Subspace-type criteria, which bad
approximability does not imply.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadEscape

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl SchmidtGames

variable (b : ℕ)

/-- A rational of height `4 q^2 < b^j` in `[a − b^(−j), a + 2 b^(−j)]`, left of `a + b^(−j)/2`. -/
def Threat (j : ℕ) (a : ℝ) : Prop :=
  ∃ (p : ℤ) (q : ℕ), 0 < q ∧ 4 * q ^ 2 < b ^ j ∧ a - 1 / (b : ℝ) ^ j ≤ p / q ∧
    (p : ℝ) / q ≤ a + 2 / (b : ℝ) ^ j ∧ (p : ℝ) / q < a + 1 / (2 * (b : ℝ) ^ j)

open Classical in
/-- Left endpoints of the chosen intervals: the right child exactly when there is a threat on
the left. -/
noncomputable def lo : ℕ → ℝ
  | 0 => 0
  | j + 1 => lo j + if Threat b j (lo j) then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0

/-- Increment at level `j`. -/
noncomputable def inc (j : ℕ) : ℝ := lo b (j + 1) - lo b j

open Classical in
theorem inc_eq (j : ℕ) :
    inc b j = if Threat b j (lo b j) then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0 := by
  unfold inc; rw [lo]; ring

variable {b}

theorem inc_nonneg (hb : 4 ≤ b) (j : ℕ) : 0 ≤ inc b j := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  rw [inc_eq]; split_ifs
  · apply div_nonneg <;> [linarith; positivity]
  · rfl

theorem inc_le (hb : 4 ≤ b) (j : ℕ) :
    inc b j ≤ ((b : ℝ) - 1) / b * (1 / b) ^ j := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have e : ((b : ℝ) - 1) / b * (1 / b) ^ j = ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
    rw [one_div_pow, pow_succ]; field_simp
  rw [e, inc_eq]; split_ifs
  · rfl
  · apply div_nonneg <;> [linarith; positivity]

theorem summable_inc (hb : 4 ≤ b) : Summable (inc b) := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Summable.of_nonneg_of_le (inc_nonneg hb) (inc_le hb) ?_
  apply Summable.mul_left
  apply summable_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by linarith)]; linarith

/-- The constructed normalized point. -/
noncomputable def zpt (b : ℕ) : ℝ := ∑' i, inc b i

theorem lo_eq_sum (j : ℕ) : lo b j = ∑ i ∈ Finset.range j, inc b i := by
  unfold inc
  rw [Finset.sum_range_sub (fun i => lo b i)]
  simp [lo]

/-- **The point lies in every chosen interval**: `lo j ≤ z ≤ lo j + b^(−j)`. -/
theorem zpt_bounds (hb : 4 ≤ b) (j : ℕ) :
    lo b j ≤ zpt b ∧ zpt b ≤ lo b j + 1 / (b : ℝ) ^ j := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := (summable_inc hb).sum_add_tsum_nat_add j
  have hsj : Summable (fun i => inc b (i + j)) := (summable_nat_add_iff j).2 (summable_inc hb)
  have hz : zpt b = lo b j + ∑' i, inc b (i + j) := by
    unfold zpt; rw [← hs, lo_eq_sum]
  have hr : (1 / (b : ℝ)) < 1 := by rw [div_lt_one hb0]; linarith
  have hgeom : ∑' i : ℕ, ((b : ℝ) - 1) / b * (1 / b) ^ (i + j) = 1 / (b : ℝ) ^ j := by
    have : (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ (i + j))
        = fun i => (((b : ℝ) - 1) / b * (1 / b) ^ j) * (1 / b) ^ i := by
      funext i; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [one_div_pow]; field_simp
  have hsum_le : ∑' i, inc b (i + j) ≤ 1 / (b : ℝ) ^ j := by
    rw [← hgeom]
    refine Summable.tsum_le_tsum (fun i => inc_le hb _) hsj ?_
    have : Summable (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    exact (summable_nat_add_iff j).2 this
  have hnn : 0 ≤ ∑' i, inc b (i + j) := tsum_nonneg fun i => inc_nonneg hb _
  constructor <;> linarith

/-- **Distance from every rational.** -/
theorem zpt_far (hb : 4 ≤ b) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    1 / (16 * (b : ℝ) * q ^ 2) ≤ |zpt b - p / q| := by
  classical
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set n := 4 * q ^ 2 with hn
  have hn0 : n ≠ 0 := by positivity
  set j := Nat.log b n + 1 with hj
  have hlt : n < b ^ j := Nat.lt_pow_succ_log_self (by omega) n
  have hle : b ^ (j - 1) ≤ n := by
    rw [show j - 1 = Nat.log b n by omega]; exact Nat.pow_log_le_self b hn0
  set ℓ := 1 / (b : ℝ) ^ j with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  -- the target bound follows from `ℓ / 4`
  have hfin : 1 / (16 * (b : ℝ) * q ^ 2) ≤ ℓ / 4 := by
    have h1 : ((b : ℝ) ^ j) ≤ b * (4 * q ^ 2) := by
      have : (b : ℝ) ^ j = b * b ^ (j - 1) := by
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have h' : (b : ℝ) ^ (j - 1) ≤ 4 * (q : ℝ) ^ 2 := by
        have : ((b ^ (j - 1) : ℕ) : ℝ) ≤ ((4 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at this; exact this
      rw [this]; exact mul_le_mul_of_nonneg_left h' hb0.le
    rw [hℓ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans hfin ?_
  set a := lo b j with ha
  set r : ℝ := p / q with hr
  obtain ⟨hz1, hz2⟩ := zpt_bounds hb j
  obtain ⟨hz3, hz4⟩ := zpt_bounds hb (j + 1)
  have hlo : lo b (j + 1) = a + if Threat b j a then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0 := by
    rw [lo]
  have hstep : (1 : ℝ) / (b : ℝ) ^ (j + 1) = ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hbig : ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) = ℓ - ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hℓb : ℓ / b ≤ ℓ / 4 := div_le_div_of_nonneg_left hℓ0.le (by norm_num) hb4
  have hhalf : 1 / (2 * (b : ℝ) ^ j) = ℓ / 2 := by rw [hℓ]; field_simp
  have htwo : 2 / (b : ℝ) ^ j = 2 * ℓ := by rw [hℓ]; ring
  rw [hstep] at hz4
  by_cases h1 : r < a - ℓ
  · rw [abs_of_pos (by linarith)]; linarith
  by_cases h2 : a + 2 * ℓ < r
  · rw [abs_of_neg (by linarith)]; linarith
  push Not at h1 h2
  by_cases h3 : r < a + ℓ / 2
  · have hT : Threat b j a := ⟨p, q, hq, hlt, by rw [← hℓ]; exact h1,
      by rw [htwo]; exact h2, by rw [hhalf]; exact h3⟩
    rw [if_pos hT, hbig] at hlo
    rw [abs_of_pos (by linarith)]; linarith
  · push Not at h3
    have hT : ¬ Threat b j a := by
      rintro ⟨p', q', hq', hlt', h1', h2', h3'⟩
      rw [← hℓ] at h1'; rw [htwo] at h2'; rw [hhalf] at h3'
      have hne : (p : ℝ) / q ≠ p' / q' := by rw [← hr]; intro h; linarith
      have hsep := CantorBadNormal.sep_rat hq hq' hne
      have hqq : 4 * (q * q') < b ^ j := by
        have : (4 * (q * q')) ^ 2 < (b ^ j) ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      have hqq' : (4 : ℝ) * (q * q') < (b : ℝ) ^ j := by exact_mod_cast hqq
      have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
      have : 4 * ℓ < 1 / ((q : ℝ) * q') := by
        rw [hℓ, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have : |(p : ℝ) / q - p' / q'| ≤ 3 * ℓ := by
        rw [← hr, abs_le]; constructor <;> linarith
      linarith
    rw [if_neg hT] at hlo
    rw [abs_of_neg (by linarith)]; linarith

/-- **The constructed point is badly approximable.** -/
theorem zpt_bad (hb : 4 ≤ b) : zpt b ∈ Bad := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Set.mem_iUnion.2 ⟨1 / (32 * b), Set.mem_iUnion.2 ⟨by positivity, ?_⟩⟩
  intro p q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine lt_of_lt_of_le ?_ (zpt_far hb p q hq)
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Bad approximability survives rational affine maps.** -/
theorem bad_affine {z : ℝ} (hz : z ∈ Bad) (A D : ℤ) (hD : D ≠ 0) {E : ℕ} (hE : 0 < E) :
    ((A : ℝ) + D * z) / E ∈ Bad := by
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.1 hz
  obtain ⟨hε0, hBA⟩ := Set.mem_iUnion.1 hε
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hD0 : (0 : ℝ) < |(D : ℝ)| := by rw [abs_pos]; exact_mod_cast hD
  refine Set.mem_iUnion.2 ⟨ε / (|(D : ℝ)| * E), Set.mem_iUnion.2 ⟨by positivity, ?_⟩⟩
  intro p q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hDq : 0 < D.natAbs * q := Nat.mul_pos (Int.natAbs_pos.2 hD) hq
  have hcast : ((D.natAbs * q : ℕ) : ℝ) = |(D : ℝ)| * q := by
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  -- the preimage rational, with denominator `|D| q`
  set p' : ℤ := (p * E - A * q) * D.sign with hp'
  have key := hBA p' (D.natAbs * q) hDq
  rw [hcast] at key
  have hpre : (p' : ℝ) / (|(D : ℝ)| * q) = (p * E - A * q) / (D * q) := by
    rw [hp']; push_cast
    rcases lt_trichotomy D 0 with h | h | h
    · have hDr : (D : ℝ) < 0 := by exact_mod_cast h
      rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg hDr]; push_cast; field_simp
    · exact absurd h hD
    · have hDr : (0 : ℝ) < D := by exact_mod_cast h
      rw [Int.sign_eq_one_of_pos h, abs_of_pos hDr]; push_cast; field_simp
  rw [hpre] at key
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hdiff : ((A : ℝ) + D * z) / E - p / q = (D / E) * (z - (p * E - A * q) / (D * q)) := by
    field_simp; ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hE0]
  have : ε / (|(D : ℝ)| * q) ^ 2 * (|(D : ℝ)| / E) = ε / (|(D : ℝ)| * E) / (q : ℝ) ^ 2 := by
    field_simp
  rw [← this]
  have := mul_lt_mul_of_pos_right key (div_pos hD0 hE0)
  linarith

/-- Badly approximable reals are irrational. -/
theorem irrational_of_bad {x : ℝ} (hx : x ∈ Bad) : Irrational x := by
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hε0, hBA⟩ := Set.mem_iUnion.1 hε
  rintro ⟨r, rfl⟩
  have := hBA r.num r.den r.den_pos
  rw [Rat.cast_def, sub_self, abs_zero] at this
  have : (0 : ℝ) < ε / (r.den : ℝ) ^ 2 := by have := r.den_pos; positivity
  linarith

/-! ## The escape real -/

open Classical in
/-- Block sequence of the badly approximable escape: `U'` exactly on the threatened levels. -/
noncomputable def badSel (U U' : ℕ) : ℕ → ℕ := sel (fun k => Threat 8192 k (lo 8192 k)) U U'

/-- `t = U/8191 + (U' − U)/8191 · z` for the badly approximable `z`. -/
theorem blockReal_badSel {U U' : ℕ} (hU : U + 2 ≤ 2 ^ 13) (hU' : U' + 2 ≤ 2 ^ 13) :
    blockReal 13 (badSel U U') = U / 8191 + ((U' : ℝ) - U) / 8191 * zpt 8192 := by
  classical
  have hB : ∀ k, badSel U U' k + 2 ≤ 2 ^ 13 := fun k => by
    rcases sel_cases (fun k => Threat 8192 k (lo 8192 k)) U U' k with h | h <;>
      rw [badSel, h] <;> omega
  have hterm : ∀ i, ((badSel U U' i : ℕ) : ℝ) / (2 ^ 13 : ℝ) ^ (i + 1)
      = (U : ℝ) / (2 ^ 13 : ℝ) ^ (i + 1) + ((U' : ℝ) - U) / 8191 * inc 8192 i := by
    intro i
    rw [inc_eq]
    simp only [badSel, sel]
    split_ifs <;> (push_cast; norm_num; try field_simp; try ring)
  unfold blockReal zpt
  rw [tsum_congr hterm, Summable.tsum_add (summable_geom_c (by norm_num) _)
    ((summable_inc (by norm_num)).mul_left _), tsum_mul_left, tsum_geom_c (by norm_num)]
  norm_num

/-- **Generic badly approximable escape from two return blocks.** -/
theorem bad_escape_of_walks {j₀ U U' : ℕ} (hj : j₀ < 3360) (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ 13) (hU' : U' + 2 ≤ 2 ^ 13) {b0 b1 b2 b3 b4 : ℕ}
    (cU : walkOK j₀ U (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true)
    (cU' : walkOK j₀ U' (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true) :
    ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
      ¬ OccursAt 2 ((m : ℝ) * x) [b0, b1, b2, b3, b4] n := by
  classical
  have hB : ∀ k, badSel U U' k + 2 ≤ 2 ^ 13 := fun k => by
    rcases sel_cases (fun k => Threat 8192 k (lo 8192 k)) U U' k with h | h <;>
      rw [badSel, h] <;> omega
  have hcB : ∀ k, walkOK j₀ (badSel U U' k) (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true :=
    fun k => by
      rcases sel_cases (fun k => Threat 8192 k (lo 8192 k)) U U' k with h | h <;>
        rw [badSel, h] <;> assumption
  have hx : ((j₀ : ℝ) + blockReal 13 (badSel U U')) / 3360
      = (((j₀ * 8191 + U : ℕ) : ℤ) + (((U' : ℤ) - U : ℤ) : ℝ) * zpt 8192) / ((3360 * 8191 : ℕ) : ℝ) := by
    rw [blockReal_badSel hU hU']; push_cast; field_simp; ring
  have hD : ((U' : ℤ) - U) ≠ 0 := by omega
  have hbad := bad_affine (zpt_bad (b := 8192) (by norm_num)) ((j₀ * 8191 + U : ℕ) : ℤ) _ hD (E := 3360 * 8191)
    (by norm_num)
  rw [← hx] at hbad
  exact ⟨_, hbad, irrational_of_bad hbad, avoid_of_blocks hj hB hcB⟩

/-- **A badly approximable `x` with no `00011` in any of `x, 3x, 5x, 7x`.** -/
theorem bad_escape_00011 : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) [0, 0, 0, 1, 1] n :=
  bad_escape_of_walks (j₀ := 959) (U := blkAB) (U' := blkBA) (b0 := 0) (b1 := 0) (b2 := 0)
    (b3 := 1) (b4 := 1) (by norm_num) (by decide) (by decide) (by decide)
    walks_00011.1 walks_00011.2

/-- **A badly approximable `x` with no `11100` in any of `x, 3x, 5x, 7x`.** -/
theorem bad_escape_11100 : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) [1, 1, 1, 0, 0] n :=
  bad_escape_of_walks (j₀ := 2400) (U := blkAB') (U' := blkBA') (b0 := 1) (b1 := 1) (b2 := 1)
    (b3 := 0) (b4 := 0) (by norm_num) (by decide) (by decide) (by decide)
    walks_11100.1 walks_11100.2

end NormalNumbers.SqrtTwoRoutes.BadEscape
