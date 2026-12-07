/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEight
import NormalNumbers.SqrtTwoRoutes.BadEscapeCofactor

/-!
# Cap `101` and width `12` stay sharp under uniform bounded waiting at every cofactor

A strengthening of `BadEight`.  The positive waiting theorem uses a quarter return in
`[N, 2N + C]`.  Grant much more: for every cofactor `H ≥ 1`, a quarter return
`dist(H 2^n x, ℤ) ≥ 1/4` inside **every** window `[N, N + L_H]` (`UniformQuarter`, with `L_H`
independent of `N`).  Even this does not beat `101` or `12`:

* `k_eight_floor`: a badly approximable `x` with `UniformQuarter x`, beating every odd `m ≤ 99`.
* `k_width_floor`: a (different) such `x` with no `11`-bit all-eight block in any odd `m x`,
  `m ≤ 101`.

The witnesses use `BadEscapeK`'s scheduled point `z (2^p)` (`p = 26`, `42`), which dodges every
fixed-cofactor dyadic grid: `|K 2^u x − P| ≥ c_K` for all `u, P` (`cofactor_affine`).
`uniform_of_cofactor` turns that into `UniformQuarter`: below `1/4` the distance doubles at each
step (`error_doubles`-style), so it cannot stay below `1/4` for more than `log₂(1/(4 c_H))` steps.

The powers-of-two controls of `EightFloor` / `EightWidth` do **not** have this property: their
block runs grow, so `H 2^n x` stays near the integers over growing stretches for
`H = Q (2^p − 1)`.

**Weight.**  Optimality of `101` and `12` within a class strictly larger than anything we hope to
prove for `√2` along these lines.  Nothing about `√2`'s own constants.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadEightK

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl SchmidtGames BadEscapeK BadEight

/-- Uniform bounded waiting at every cofactor. -/
def UniformQuarter (x : ℝ) : Prop :=
  ∀ H : ℕ, 1 ≤ H → ∃ L : ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ n ≤ N + L ∧
    ∀ P : ℤ, (1 : ℝ) / 4 ≤ |(H : ℝ) * 2 ^ n * x - P|

/-- Below `1/4`, the distance to the integers doubles. -/
theorem doubles {y : ℝ} {P P' : ℤ} (h : |y - P| < 1 / 4) (h' : |2 * y - P'| < 1 / 4) :
    |2 * y - P'| = 2 * |y - P| := by
  have hPP : P' = 2 * P := by
    have h1 : |((P' : ℝ) - 2 * P)| < 1 := by
      calc |((P' : ℝ) - 2 * P)| = |(2 * y - 2 * P) - (2 * y - P')| := by ring_nf
        _ ≤ |2 * y - 2 * P| + |2 * y - P'| := abs_sub _ _
        _ = 2 * |y - P| + |2 * y - P'| := by
          rw [show (2 : ℝ) * y - 2 * P = 2 * (y - P) by ring, abs_mul, abs_two]
        _ < 1 := by linarith
    have h2 : |((P' - 2 * P : ℤ) : ℝ)| < 1 := by push_cast; exact h1
    rw [← Int.cast_abs] at h2
    have : |P' - 2 * P| < 1 := by exact_mod_cast h2
    have := abs_lt.1 this
    omega
  subst hPP
  push_cast
  rw [show (2 : ℝ) * y - 2 * P = 2 * (y - P) by ring, abs_mul, abs_two]

/-- **Cofactor dodging gives uniform bounded waiting.** -/
theorem uniform_of_cofactor {x : ℝ}
    (hK : ∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ), c ≤ |(K : ℝ) * 2 ^ u * x - P|) :
    UniformQuarter x := by
  intro H hH
  obtain ⟨c, hc, hcH⟩ := hK H hH
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / (4 * c)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨L, fun N => ?_⟩
  by_contra hno
  push Not at hno
  -- every n in [N, N + L] has a near integer
  have hnear : ∀ k ≤ L, ∃ P : ℤ, |(H : ℝ) * 2 ^ (N + k) * x - P| < 1 / 4 := by
    intro k hk
    obtain ⟨P, hP⟩ := hno (N + k) (by omega) (by omega)
    exact ⟨P, hP⟩
  have key : ∀ k ≤ L, ∃ P : ℤ, |(H : ℝ) * 2 ^ (N + k) * x - P| < 1 / 4 ∧
      2 ^ k * c ≤ |(H : ℝ) * 2 ^ (N + k) * x - P| := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨P, hP⟩ := hnear 0 (Nat.zero_le _)
      exact ⟨P, hP, by simpa using hcH (N + 0) P⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP, hPc⟩ := ih (by omega)
      obtain ⟨P', hP'⟩ := hnear (k + 1) hk
      have e : (H : ℝ) * 2 ^ (N + (k + 1)) * x = 2 * ((H : ℝ) * 2 ^ (N + k) * x) := by
        rw [show N + (k + 1) = N + k + 1 by ring, pow_succ]; ring
      rw [e] at hP' ⊢
      refine ⟨P', hP', ?_⟩
      rw [doubles hP hP', pow_succ]
      nlinarith
  obtain ⟨P, hP, hPc⟩ := key L le_rfl
  have : 1 / 4 ≤ 2 ^ L * c := by
    rw [div_lt_iff₀ (by positivity)] at hL
    linarith
  linarith

/-! ## The scheduled selector at base `2^p` -/

open Classical in
/-- `BadEscapeK`'s cofactor schedule at base `2^p`. -/
noncomputable def kSelP (p U U' : ℕ) : ℕ → ℕ :=
  sel (fun k => Threat (2 ^ p) (threats (2 ^ p)) k (lo (2 ^ p) (threats (2 ^ p)) k)) U U'

theorem kSelP_cases (p U U' k : ℕ) : kSelP p U U' k = U ∨ kSelP p U U' k = U' :=
  sel_cases _ U U' k

theorem blockReal_kSelP {p U U' : ℕ} (hp : 2 ≤ p) :
    blockReal p (kSelP p U U') =
      U / ((2 : ℝ) ^ p - 1) + ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * z (2 ^ p) := by
  classical
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have hterm : ∀ i, ((kSelP p U U' i : ℕ) : ℝ) / (2 ^ p : ℝ) ^ (i + 1)
      = (U : ℝ) / (2 ^ p : ℝ) ^ (i + 1) +
        ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * inc (2 ^ p) (threats (2 ^ p)) i := by
    intro i
    rw [inc_eq]
    simp only [kSelP, sel]
    push_cast
    split_ifs
    · field_simp
      ring
    · simp
  unfold blockReal z zpt
  rw [tsum_congr hterm, Summable.tsum_add (summable_geom_c (by omega) _)
    ((summable_inc hb).mul_left _), tsum_mul_left, tsum_geom_c (by omega)]

/-- The constructed point is badly approximable and dodges every fixed-cofactor grid. -/
theorem k_point {Q j₀ p U U' : ℕ} (hQ : 0 < Q) (hp : 2 ≤ p) (hne : U ≠ U') :
    ((j₀ : ℝ) + blockReal p (kSelP p U U')) / Q ∈ Bad ∧
    ∀ K : ℕ, 1 ≤ K → ∃ c > 0, ∀ (u : ℕ) (P : ℤ),
      c ≤ |(K : ℝ) * 2 ^ u * (((j₀ : ℝ) + blockReal p (kSelP p U U')) / Q) - P| := by
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : 1 < 2 ^ p := by omega
  have h1r : (1 : ℝ) < 2 ^ p := by exact_mod_cast h1
  have hx : ((j₀ : ℝ) + blockReal p (kSelP p U U')) / Q
      = (((j₀ * (2 ^ p - 1) + U : ℕ) : ℤ) + (((U' : ℤ) - U : ℤ) : ℝ) * z (2 ^ p)) /
        ((Q * (2 ^ p - 1) : ℕ) : ℝ) := by
    rw [blockReal_kSelP hp]
    have hc : (((2 ^ p - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [Nat.cast_mul, hc]
    have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
    ring
  have hD : ((U' : ℤ) - U) ≠ 0 := by omega
  have hE : 0 < Q * (2 ^ p - 1) := Nat.mul_pos hQ (by omega)
  rw [hx]
  exact ⟨BadEscape.bad_affine (z_bad hb) _ _ hD hE,
    cofactor_affine (w := z (2 ^ p))
      (fun K hK => ⟨_, by positivity, fun u N => zpt_cofactor hb hK u N⟩) _ _ hD hE⟩

/-! ## The two floors in the uniform-waiting class -/

/-- **Odd `m ≤ 99` beaten by a badly approximable `x` with uniform waiting at every cofactor.** -/
theorem k_eight_floor : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ UniformQuarter x ∧
    ∀ m : ℕ, Odd m → m ≤ 99 →
      ∃ T : List ℕ, T.length = 3 ∧ (∀ d ∈ T, d < 2) ∧ ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) T n := by
  obtain ⟨hbad, hK⟩ := k_point (Q := 131072) (j₀ := 51609) (p := 26) (U := 13420953)
    (U' := 38586777) (by norm_num) (by norm_num) (by norm_num)
  have hesc := avoid8_sel (Q := 131072) (j₀ := 51609) (p := 26) (U := 13420953) (U' := 38586777)
    (by norm_num) (by norm_num) _ (kSelP_cases 26 _ _) (by norm_num) (by norm_num)
  refine ⟨_, hbad, BadEscape.irrational_of_bad hbad, uniform_of_cofactor hK, fun m hodd hm => ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  have hk : k < 50 := by omega
  have hck := List.all_eq_true.mp EightFloor.codes_ok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hc8, cU⟩, cU'⟩ := hck
  set c := EightFloor.codes.getD k 0
  refine ⟨[c / 4 % 2, c / 2 % 2, c % 2], rfl, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · exact hesc (2 * k + 1) c (by omega) cU cU' _ _ _ (by omega)

/-- **Width `11` beaten at cap `101` by a (different) such `x`.** -/
theorem k_width_floor : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ UniformQuarter x ∧
    ∀ m : ℕ, Odd m → m ≤ 101 → ∀ n,
      ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
        ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 ((m : ℝ) * x) T (n + k) := by
  obtain ⟨hbad, hK⟩ := k_point (Q := 2 ^ 22) (j₀ := 1091752) (p := 42) (U := 1448768219304)
    (U' := 2891877230760) (by norm_num) (by norm_num) (by norm_num)
  have hx := BadEscape.irrational_of_bad hbad
  refine ⟨_, hbad, hx, uniform_of_cofactor hK, ?_⟩
  exact width_sel _ (kSelP_cases 42 _ _) (by exact_mod_cast hx)

end NormalNumbers.SqrtTwoRoutes.BadEightK
