/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEscape
import NormalNumbers.SqrtTwoRoutes.EightWidth

/-!
# The cap `101` and the width `12` are sharp on badly approximable numbers

The sharpness question: the bounded waiting theorem `EightWaitTime.block_wait` uses only
`QuarterReturn`, a property of every badly approximable number.  Can bad approximability alone
beat the cap `101` or the width `12`?  No:

* `bad_eight_floor`: a **badly approximable** `x` such that every odd `m ≤ 99` misses some binary
  triple in `m x` entirely.
* `bad_width_floor`: a (different) **badly approximable** `x` such that for every odd `m ≤ 101`, no
  `11`-bit block of `m x` contains all eight triples.

Both reuse the exclusion walks of `EightFloor` (modulus `2^17`, `26`-bit blocks) and `EightWidth`
(modulus `2^22`, `42`-bit blocks).  Those walks accept **any** sequence of the two return blocks,
so the powers-of-two selector is replaced by `BadEscape`'s threat selector at base `2^p`
(`badSelP`).  Then `t = U/(2^p − 1) + (U' − U)/(2^p − 1) · zpt (2^p)`, and `x = (j₀ + t)/Q` is a
nonzero rational affine image of the badly approximable `zpt (2^p)` (`bad_affine`).

**Weight.**  So improving the universal guarantees `101` / `12` must use more of `√2` than bad
approximability.  Nothing is said about `√2`'s own optimal constants, or about all quadratic
irrationals.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadEight

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl SchmidtGames BadEscape PowThreeCells PowThreeBridge EightChecker EightBridge

open Classical in
/-- The threat selector at base `2^p`: block `U'` exactly on the threatened levels. -/
noncomputable def badSelP (p U U' : ℕ) : ℕ → ℕ :=
  sel (fun k => Threat (2 ^ p) k (lo (2 ^ p) k)) U U'

theorem badSelP_cases (p U U' k : ℕ) : badSelP p U U' k = U ∨ badSelP p U U' k = U' :=
  sel_cases _ U U' k

/-- `t = U/(2^p − 1) + (U' − U)/(2^p − 1) · zpt (2^p)`. -/
theorem blockReal_badSelP {p U U' : ℕ} (hp : 2 ≤ p) :
    blockReal p (badSelP p U U') =
      U / ((2 : ℝ) ^ p - 1) + ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * zpt (2 ^ p) := by
  classical
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have hterm : ∀ i, ((badSelP p U U' i : ℕ) : ℝ) / (2 ^ p : ℝ) ^ (i + 1)
      = (U : ℝ) / (2 ^ p : ℝ) ^ (i + 1) + ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * inc (2 ^ p) i := by
    intro i
    rw [inc_eq]
    simp only [badSelP, sel]
    push_cast
    split_ifs
    · field_simp
      ring
    · simp
  unfold blockReal zpt
  rw [tsum_congr hterm, Summable.tsum_add (summable_geom_c (by omega) _)
    ((summable_inc hb).mul_left _), tsum_mul_left, tsum_geom_c (by omega)]

/-- `(j₀ + t)/Q` is badly approximable for the threat selector. -/
theorem bad_point {Q j₀ p U U' : ℕ} (hQ : 0 < Q) (hp : 2 ≤ p) (hne : U ≠ U') :
    ((j₀ : ℝ) + blockReal p (badSelP p U U')) / Q ∈ Bad := by
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : 1 < 2 ^ p := by omega
  have h1r : (1 : ℝ) < 2 ^ p := by exact_mod_cast h1
  have hx : ((j₀ : ℝ) + blockReal p (badSelP p U U')) / Q
      = (((j₀ * (2 ^ p - 1) + U : ℕ) : ℤ) + (((U' : ℤ) - U : ℤ) : ℝ) * zpt (2 ^ p)) /
        ((Q * (2 ^ p - 1) : ℕ) : ℝ) := by
    rw [blockReal_badSelP hp]
    have hc : (((2 ^ p - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [Nat.cast_mul, hc]
    have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
    ring
  have hD : ((U' : ℤ) - U) ≠ 0 := by omega
  rw [hx]
  exact bad_affine (zpt_bad hb) _ _ hD (Nat.mul_pos hQ (by omega))

/-! ## The two exclusion walks, for any selector of the two blocks -/

/-- `EightFloor.escape8`, second half, for any sequence of the two blocks. -/
theorem avoid8_sel {Q j₀ p U U' : ℕ} (hj : j₀ < Q) (hp : 1 ≤ p) (B : ℕ → ℕ)
    (hBv : ∀ k, B k = U ∨ B k = U') (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p) :
    ∀ m c : ℕ, 0 < m → EightFloor.walkOK8 Q j₀ p U m c = true →
      EightFloor.walkOK8 Q j₀ p U' m c = true →
        ∀ b0 b1 b2 : ℕ, 4 * b0 + 2 * b1 + b2 = c → ∀ n,
          ¬ OccursAt 2 ((m : ℝ) * (((j₀ : ℝ) + blockReal p B) / Q)) [b0, b1, b2] n := by
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by rcases hBv k with h | h <;> rw [h] <;> omega
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  intro m c hm cU cU' b0 b1 b2 hc n hocc
  have hcB : ∀ k, EightFloor.walkOK8 Q j₀ p (B k) m c = true := fun k => by
    rcases hBv k with h | h <;> rw [h] <;> assumption
  have hpath := EightFloor.pathQ_blocks (Q := Q) (j₀ := j₀) hp
    (fun k => (EightFloor.walkOK8_spec (hcB k)).1) hdig n
  obtain ⟨j, h1, h2, h3⟩ := EightFloor.code_of_cell hj ht0 ht1 n m hm
  have hv := EightFloor.value_of_occurs3 hocc
  rw [hpath] at h1 h2
  exact EightFloor.missesCode_spec
    ((EightFloor.walkOK8_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega))) h1 h2 (by omega)

/-- **A badly approximable `x` beating every odd `m ≤ 99`**: each `m x` misses some triple. -/
theorem bad_eight_floor : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ ∀ m : ℕ, Odd m → m ≤ 99 →
    ∃ T : List ℕ, T.length = 3 ∧ (∀ d ∈ T, d < 2) ∧ ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) T n := by
  have hbad := bad_point (Q := 131072) (j₀ := 51609) (p := 26) (U := 13420953) (U' := 38586777)
    (by norm_num) (by norm_num) (by norm_num)
  have hesc := avoid8_sel (Q := 131072) (j₀ := 51609) (p := 26) (U := 13420953) (U' := 38586777)
    (by norm_num) (by norm_num) _ (badSelP_cases 26 _ _) (by norm_num) (by norm_num)
  refine ⟨_, hbad, irrational_of_bad hbad, fun m hodd hm => ?_⟩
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

/-- `EightWidth.width_floor`'s exclusion for any sequence of the two `42`-bit blocks. -/
theorem width_sel (B : ℕ → ℕ) (hBv : ∀ k, B k = 1448768219304 ∨ B k = 2891877230760)
    (hx : Irrational (((1091752 : ℕ) + blockReal 42 B) / ((2 ^ 22 : ℕ) : ℝ))) :
    ∀ m : ℕ, Odd m → m ≤ 101 → ∀ n,
    ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 ((m : ℝ) * ((((1091752 : ℕ) : ℝ) + blockReal 42 B) /
        ((2 ^ 22 : ℕ) : ℝ))) T (n + k) := by
  set Q : ℕ := 2 ^ 22
  set j₀ : ℕ := 1091752
  set U : ℕ := 1448768219304
  set U' : ℕ := 2891877230760
  have hj : j₀ < Q := by norm_num [j₀, Q]
  have hB : ∀ k, B k + 2 ≤ 2 ^ 42 := fun k => by
    rcases hBv k with h | h <;> rw [h] <;> norm_num
  set t := blockReal 42 B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one (by norm_num) hB
  intro m hm hcap n
  obtain ⟨k, rfl⟩ := hm
  have hk : k < 51 := by omega
  have hok := List.all_eq_true.1 EightWidth.walks_ok k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at hok
  have hcB : ∀ b, EightWidth.walkOKW Q j₀ 42 (B b) 11 (2 * k + 1) = true := fun b => by
    rcases hBv b with h | h <;> rw [h]
    exacts [hok.1, hok.2]
  have hspec : ∀ b, walkQ Q j₀ 42 (B b) 42 = j₀ ∧ ∀ r < 42,
      coverOK Q 11 (EightWidth.maskW 11) (2 * k + 1) (walkQ Q j₀ 42 (B b) r) = true := fun b => by
    have := hcB b
    unfold EightWidth.walkOKW at this
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at this
    exact ⟨this.1, this.2⟩
  have hdig : ∀ b r, r < 42 → dg t (42 * b + r) = bitP 42 (B b) r := by
    intro b r hr
    rw [dg_blockReal (by norm_num) hB b r hr]; rfl
  have hpath := EightFloor.pathQ_blocks (Q := Q) (j₀ := j₀) (by norm_num)
    (fun b => (hspec b).1) hdig n
  have hcell : cellQ Q (((j₀ : ℝ) + t) / Q) n = walkQ Q j₀ 42 (B (n / 42)) (n % 42) := by
    rw [EightWidth.cellQ_eq hj ht0 ht1, hpath]
  have hcov := (hspec (n / 42)).2 (n % 42) (Nat.mod_lt _ (by norm_num))
  have hgood := good_window hx (by norm_num [Q]) (by omega) hcov hcell
  exact EightWidth.not_all_of_bad (EightWidth.maskW_spec _ hgood)

/-- **A badly approximable `x` with no `11`-bit all-eight block** in any odd `m x`, `m ≤ 101`. -/
theorem bad_width_floor : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ ∀ m : ℕ, Odd m → m ≤ 101 → ∀ n,
    ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 ((m : ℝ) * x) T (n + k) := by
  have hbad := bad_point (Q := 2 ^ 22) (j₀ := 1091752) (p := 42) (U := 1448768219304)
    (U' := 2891877230760) (by norm_num) (by norm_num) (by norm_num)
  have hx := irrational_of_bad hbad
  refine ⟨_, hbad, hx, ?_⟩
  exact width_sel _ (badSelP_cases 42 _ _) (by exact_mod_cast hx)

end NormalNumbers.SqrtTwoRoutes.BadEight
