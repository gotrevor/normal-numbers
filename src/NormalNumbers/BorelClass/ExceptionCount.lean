/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.Amplify
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven
import Architect

/-!
# The ruler read from above: at most `H^2.7` exceptions of height `H`

Lane E; see `Amplify.lean` (the ruler).

`Amplify.allQuadHit_iff_sparse` turns "every quadratic irrational has `11`" into a count of
`Amplify.exceptions`, and `Amplify.amplify` bounds that count from below once it is nonzero.
Nothing bounded it from above.  This file does, by the cheapest argument available.

* `exceptions_ncard_le`: if `3H ≤ 2^n` then there are at most `2 (2H+1)² fib (n+2)` exceptions of
  height `≤ H`.  Fix `a, b` and a dyadic cell of width `2^-n`.  Two roots `x, x'` in the cell
  have constants with `|c - c'| = |x - x'| · |a (x + x') + b| < 3H / 2^n ≤ 1`
  (`const_eq_of_same_cell`), so the cell fixes `c`, hence at most two roots.  Only the
  `fib (n+2)` cells with no `11` can hold an exception.
* `ExceptionExponent p q`: the count is `O(H^(p/q))`, written `ncard^q ≤ C H^p`.
* `exceptionExponent_27_10`: the exponent `2.7` holds (the argument gives
  `2 + log₂ φ ≈ 2.694`).
* `allQuadHit_iff_exceptionExponent`: the exponent `1/3` is *equivalent* to `AllQuadHit`
  (`1/3 < log₄ φ ≈ 0.347`, so `amplify` contradicts it as soon as one exception exists).

So the ruler now has two marks: `2.7` proved, `1/3` equivalent to the target.

**Weight.**  The upper bound is equidistribution of quadratic roots at scale `1/H` and nothing
else: it uses no property of a root beyond its first `log₂ 3H` digits.  It is the class analogue
of `SqrtBlock.sqrt_free_le`.  When this file was written every exponent between `1/3` and `2.7`
was open; lane E lap 22 proved `2.4` (`ExceptionCountTwo.exceptionExponent_12_5`, scale `H^-2`,
elementary), and the cell count at scale `H^-3` is the open node `CubicCell.CubicCellCount`.
Nothing here touches a single number.
-/

namespace NormalNumbers.BorelClass.ExceptionCount

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.SqrtTwoRoutes.MenuCount
open NormalNumbers.SqrtTwoRoutes.MenuCoverEleven
open NormalNumbers.BorelClass.Amplify

/-! ## One cell, one constant -/

theorem code_eq_floor {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    MenuCount.code n x = ⌊(2 : ℝ) ^ n * x⌋ := by
  unfold MenuCount.code
  rw [Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩]

/-- The first `n` digits of an exception form an `11`-free word. -/
theorem code_mem_free11_of_exception {H : ℕ} {x : ℝ} (hx : IsException H x) (n : ℕ) :
    MenuCount.code n x ∈ free11 n := by
  obtain ⟨-, -, -, hfree, -⟩ := hx
  refine code_mem_free11 n x fun i _ hp => hfree i ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · simpa using hp.1
  · simpa using hp.2

/-- **One cell, one constant.**  Two roots in `(0, 1)` with the same `a, b` of height `≤ H` and
the same first `n` digits, `3H ≤ 2^n`, have the same constant term. -/
theorem const_eq_of_same_cell {H n : ℕ} (hn : 3 * H ≤ 2 ^ n) {a b c c' : ℤ}
    (ha : |a| ≤ (H : ℤ)) (hb : |b| ≤ (H : ℤ)) {x x' : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hx0' : 0 < x') (hx1' : x' < 1)
    (hcode : MenuCount.code n x = MenuCount.code n x')
    (hr : (a : ℝ) * x ^ 2 + b * x + c = 0) (hr' : (a : ℝ) * x' ^ 2 + b * x' + c' = 0) :
    c = c' := by
  rw [code_eq_floor hx0 hx1, code_eq_floor hx0' hx1'] at hcode
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ n * x)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have h3 := Int.floor_le ((2 : ℝ) ^ n * x')
  have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x')
  rw [hcode] at h1 h2
  have hd : |x - x'| * 2 ^ n < 1 := by
    have e : |x - x'| * 2 ^ n = |2 ^ n * x - 2 ^ n * x'| := by
      rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]
    rw [e, abs_lt]
    constructor <;> linarith
  have haR : |(a : ℝ)| ≤ H := by exact_mod_cast ha
  have hbR : |(b : ℝ)| ≤ H := by exact_mod_cast hb
  have hs0 : 0 ≤ x + x' := by linarith
  have hs2 : x + x' ≤ 2 := by linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hs : |(a : ℝ) * (x + x') + b| ≤ 3 * H := by
    rw [abs_le] at haR hbR ⊢
    have u1 := mul_nonneg (sub_nonneg.2 haR.2) hs0
    have u2 := mul_nonneg (show (0 : ℝ) ≤ a + H by linarith [haR.1]) hs0
    have u3 := mul_nonneg hH0 (sub_nonneg.2 hs2)
    constructor <;> nlinarith
  have hD : ((c' - c : ℤ) : ℝ) = (x - x') * ((a : ℝ) * (x + x') + b) := by
    push_cast
    linear_combination hr' - hr
  have habs : |((c' - c : ℤ) : ℝ)| < 1 := by
    rw [hD, abs_mul]
    have h5 : |x - x'| * |(a : ℝ) * (x + x') + b| ≤ |x - x'| * (3 * H) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    have h6 : (3 * (H : ℝ)) ≤ 2 ^ n := by exact_mod_cast hn
    have h7 : |x - x'| * (3 * H) ≤ |x - x'| * 2 ^ n :=
      mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    linarith
  have h0 : c' - c = 0 := by
    have : |c' - c| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  omega

/-! ## The count -/

open Classical in
/-- **The ruler from above.**  If `3H ≤ 2^n`, at most `2 (2H+1)² fib (n+2)` quadratic irrationals
of height `≤ H` in `(0, 1)` have no `11`. -/
@[blueprint (title := "At most 2 (2H+1)^2 fib(n+2) exceptions of height H when 3H <= 2^n")]
theorem exceptions_ncard_le (H n : ℕ) (hn : 3 * H ≤ 2 ^ n) :
    (exceptions H).ncard ≤ 2 * (2 * H + 1) ^ 2 * Nat.fib (n + 2) := by
  set E := (exceptions_finite H).toFinset with hE
  have hmem : ∀ x, x ∈ E ↔ IsException H x := fun x => by
    rw [hE, Set.Finite.mem_toFinset]; rfl
  let I : Finset ℤ := Finset.Icc (-(H : ℤ)) H
  let T : Finset (ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ free11 n
  let R : ℤ × ℤ × ℤ → Finset ℝ := fun t =>
    E.filter fun x => MenuCount.code n x = t.2.2 ∧
      ∃ c : ℤ, t.1 ≠ 0 ∧ (t.1 : ℝ) * x ^ 2 + t.2.1 * x + c = 0
  have hsub : E ⊆ T.biUnion R := by
    intro x hx
    have hx' := (hmem x).1 hx
    obtain ⟨-, -, -, -, a, b, c, ha0, ha, hb, -, hroot⟩ := hx'
    refine Finset.mem_biUnion.2 ⟨(a, b, MenuCount.code n x), ?_, ?_⟩
    · simp only [T, I, Finset.mem_product, Finset.mem_Icc]
      rw [abs_le] at ha hb
      exact ⟨ha, hb, code_mem_free11_of_exception ((hmem x).1 hx) n⟩
    · exact Finset.mem_filter.2 ⟨hx, rfl, c, ha0, hroot⟩
  have hfib : ∀ t ∈ T, (R t).card ≤ 2 := by
    rintro ⟨a, b, k⟩ ht
    simp only [T, I, Finset.mem_product, Finset.mem_Icc] at ht
    obtain ⟨ha, hb, -⟩ := ht
    have ha' : |a| ≤ (H : ℤ) := abs_le.2 ha
    have hb' : |b| ≤ (H : ℤ) := abs_le.2 hb
    rcases (R (a, b, k)).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · rw [h0]; simp
    · obtain ⟨hx₀E, hk₀, c₀, ha0, hr₀⟩ := Finset.mem_filter.1 hx₀
      obtain ⟨-, h00, h01, -, -⟩ := (hmem x₀).1 hx₀E
      have hsubset : R (a, b, k) ⊆ {QuadTail.rootP a b c₀, QuadTail.rootM a b c₀} := by
        intro x hx
        obtain ⟨hxE, hk, c, -, hr⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, h0, h1, -, -⟩ := (hmem x).1 hxE
        have hc : c = c₀ :=
          const_eq_of_same_cell hn ha' hb' h0 h1 h00 h01 (hk.trans hk₀.symm) hr hr₀
        subst hc
        rcases QuadTail.root_cases a b c ha0 x hr with h | h
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsubset).trans Finset.card_le_two
  have hIcard : I.card = 2 * H + 1 := by
    simp only [I, Int.card_Icc]; omega
  have hT : T.card ≤ (2 * H + 1) ^ 2 * Nat.fib (n + 2) := by
    have hf := card_free11 n
    have e : T.card = (2 * H + 1) ^ 2 * (free11 n).card := by
      simp only [T, Finset.card_product, hIcard]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ hf
  calc (exceptions H).ncard = E.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ (T.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (R t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hfib
    _ = 2 * T.card := by simp [mul_comm]
    _ ≤ 2 * ((2 * H + 1) ^ 2 * Nat.fib (n + 2)) := Nat.mul_le_mul_left 2 hT
    _ = 2 * (2 * H + 1) ^ 2 * Nat.fib (n + 2) := by ring

/-! ## Fibonacci against powers -/

/-- `fib (n+2) ≤ 2 · (81/50)^n`. -/
theorem fib_le_pow : ∀ n, 50 ^ n * Nat.fib (n + 2) ≤ 2 * 81 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := fib_le_pow (n + 1)
    have h0 := fib_le_pow n
    have hf : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1 + 2) := Nat.fib_add_two
    have e1 : 50 ^ (n + 2) = 2500 * 50 ^ n := by ring
    have e2 : 50 ^ (n + 1) = 50 * 50 ^ n := by ring
    have e3 : 81 ^ (n + 2) = 6561 * 81 ^ n := by ring
    have e4 : 81 ^ (n + 1) = 81 * 81 ^ n := by ring
    have h81 : 0 < 81 ^ n := by positivity
    rw [e2, e4] at h1
    rw [hf, e1, e3]
    nlinarith

/-- `fib (n+2)^10 ≤ 1024 · 128^n`, because `(81/50)^10 ≤ 128`. -/
theorem fib_pow_ten_le (n : ℕ) : Nat.fib (n + 2) ^ 10 ≤ 1024 * 128 ^ n := by
  have h := Nat.pow_le_pow_left (fib_le_pow n) 10
  have h81 : (81 : ℕ) ^ 10 ≤ 128 * 50 ^ 10 := by norm_num
  have h2 : ((81 : ℕ) ^ 10) ^ n ≤ (128 * 50 ^ 10) ^ n := Nat.pow_le_pow_left h81 n
  have e2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [mul_pow, mul_pow, pow_right_comm 50 n 10, pow_right_comm 81 n 10, e2] at h
  rw [mul_pow] at h2
  have hpos : 0 < ((50 : ℕ) ^ 10) ^ n := by positivity
  generalize ((50 : ℕ) ^ 10) ^ n = P at h h2 hpos
  generalize ((81 : ℕ) ^ 10) ^ n = Q at h h2
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc P * Nat.fib (n + 2) ^ 10 ≤ 1024 * Q := h
    _ ≤ 1024 * (128 ^ n * P) := Nat.mul_le_mul_left _ h2
    _ = P * (1024 * 128 ^ n) := by ring

/-- `(8/5)^m ≤ fib (m+2)`. -/
theorem pow_le_fib : ∀ m, 8 ^ m ≤ 5 ^ m * Nat.fib (m + 2)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have h1 := pow_le_fib (m + 1)
    have h0 := pow_le_fib m
    have hf : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := Nat.fib_add_two
    have e1 : 8 ^ (m + 2) = 64 * 8 ^ m := by ring
    have e2 : 8 ^ (m + 1) = 8 * 8 ^ m := by ring
    have e3 : 5 ^ (m + 2) = 25 * 5 ^ m := by ring
    have e4 : 5 ^ (m + 1) = 5 * 5 ^ m := by ring
    have h8 : 0 < 8 ^ m := by positivity
    rw [e2, e4] at h1
    rw [hf, e1, e3]
    nlinarith

theorem exists_pow_gap (K : ℕ) : ∃ m, K * 500 ^ m < 512 ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K : ℝ) (show (1 : ℝ) < 512 / 500 by norm_num)
  refine ⟨m, ?_⟩
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm
  exact_mod_cast hm

/-! ## The two marks on the ruler -/

/-- **The ruler as an exponent.**  The exception count is `O(H^(p/q))`. -/
def ExceptionExponent (p q : ℕ) : Prop :=
  ∃ C : ℕ, ∀ H : ℕ, (exceptions H).ncard ^ q ≤ C * H ^ p

theorem exceptions_zero : exceptions 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨-, -, -, -, a, b, c, ha0, ha, -, -, -⟩
  simp only [Nat.cast_zero, abs_nonpos_iff] at ha
  exact ha0 ha

/-- **Proved mark: exponent `2.7`.**  (The argument gives `2 + log₂ φ ≈ 2.694`.) -/
@[blueprint (title := "The exception count of the ruler is O(H^2.7)")]
theorem exceptionExponent_27_10 : ExceptionExponent 27 10 := by
  refine ⟨18 ^ 10 * 1024 * 6 ^ 7, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero]; simp
  set n := Nat.log 2 (3 * H) + 1 with hn
  have h3 : 3 * H ≤ 2 ^ n := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h6 : 2 ^ n ≤ 6 * H := by
    have := Nat.pow_log_le_self 2 (show 3 * H ≠ 0 by omega)
    rw [hn, pow_succ]
    omega
  have hcount := exceptions_ncard_le H n h3
  have hF := fib_pow_ten_le n
  have h128 : 128 ^ n ≤ (6 * H) ^ 7 := by
    have e : (128 : ℕ) = 2 ^ 7 := by norm_num
    rw [e, pow_right_comm]
    exact Nat.pow_le_pow_left h6 7
  have hA : 2 * (2 * H + 1) ^ 2 ≤ 18 * H ^ 2 := by nlinarith
  calc (exceptions H).ncard ^ 10
      ≤ (2 * (2 * H + 1) ^ 2 * Nat.fib (n + 2)) ^ 10 := Nat.pow_le_pow_left hcount 10
    _ ≤ (18 * H ^ 2 * Nat.fib (n + 2)) ^ 10 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hA) 10
    _ = 18 ^ 10 * H ^ 20 * Nat.fib (n + 2) ^ 10 := by ring
    _ ≤ 18 ^ 10 * H ^ 20 * (1024 * 128 ^ n) := Nat.mul_le_mul_left _ hF
    _ ≤ 18 ^ 10 * H ^ 20 * (1024 * (6 * H) ^ 7) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h128)
    _ = 18 ^ 10 * 1024 * 6 ^ 7 * H ^ 27 := by ring

/-- **Open node: the equidistribution mark `2.1`.**  Not proved, not cited.

What it would take: `exceptions_ncard_le` reads only the first `log₂ 3H` digits, the scale at
which the roots of a fixed `(a, b)` pencil are separated.  Reading `3 log₂ H` digits needs the
roots `(-b ± √(b² - 4ac)) / 2a` equidistributed at scale `H^-3`.  With perfect
equidistribution the count is `H³ (φ/2)^(3 log₂ H) = H^(3 log₂ φ)`, exponent `≈ 2.083`.

Correction (lane E lap 23): this docstring first said that the scale `H^-2` already needs van
der Corput on `∑ e(t √(u - v c))`.  That is false: `ExceptionCountTwo.exceptionExponent_12_5`
reaches `H^-2` (exponent `2.389`) by separation of fractions alone.  The scale `H^-3` is the
open node `CubicCell.CubicCellCount`, which implies this mark
(`CubicCell.equidistributionMark_of_cubicCellCount`); its crux is the fine-scale distribution
of roots of quadratic congruences.  A transfer from an exponential-sum discrepancy bound would
need discrepancy about `H^-2.94`, so that route is not credited either.

The mark `2.1` is conjectural (no proof route is credited; see above); if
`AllQuadHit` holds it is trivially true.  Heuristic limit, not a
theorem: a statement of equidistribution type cannot go below `3 log₂ φ`, because there are
only about `H³` roots, so cells narrower than `H^-3` are empty on average.  The target `1/3`
is on the far side of that limit. -/
def EquidistributionMark : Prop := ExceptionExponent 21 10

/-- Exponent `1/3` forces the count to zero: `amplify` grows like `φ^m > 4^(m/3)`. -/
theorem allQuadHit_of_exceptionExponent (h : ExceptionExponent 1 3) : QuadTail.AllQuadHit := by
  obtain ⟨C, hC⟩ := h
  rw [allQuadHit_iff_sparse]
  intro H _
  obtain ⟨m, hm⟩ := exists_pow_gap (C * (12 * H))
  refine ⟨m, ?_⟩
  have h1 := hC (12 * H * 4 ^ m)
  have h2 := Nat.pow_le_pow_left (pow_le_fib m) 3
  by_contra hcon
  push Not at hcon
  have h3 := Nat.pow_le_pow_left hcon 3
  have e8 : ((8 : ℕ) ^ m) ^ 3 = 512 ^ m := by rw [pow_right_comm]; norm_num
  have e5 : ((5 : ℕ) ^ m) ^ 3 = 125 ^ m := by rw [pow_right_comm]; norm_num
  have e500 : (500 : ℕ) ^ m = 125 ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
  rw [mul_pow, e8, e5] at h2
  rw [pow_one] at h1
  have h4 : 512 ^ m ≤ 125 ^ m * (C * (12 * H * 4 ^ m)) :=
    h2.trans (Nat.mul_le_mul_left _ (h3.trans h1))
  have h5 : 125 ^ m * (C * (12 * H * 4 ^ m)) = C * (12 * H) * 500 ^ m := by
    rw [e500]; ring
  rw [h5] at h4
  exact absurd hm (not_lt.2 h4)

/-- **Target mark: exponent `1/3` is the individual statement.** -/
@[blueprint (title := "AllQuadHit iff the exception count is O(H^(1/3))")]
theorem allQuadHit_iff_exceptionExponent : QuadTail.AllQuadHit ↔ ExceptionExponent 1 3 :=
  ⟨fun h => ⟨0, fun H => by rw [(allQuadHit_iff_no_exception.mp h) H]; simp⟩,
    allQuadHit_of_exceptionExponent⟩

end NormalNumbers.BorelClass.ExceptionCount
