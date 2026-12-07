/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleCountFive

/-!
# `11` in `√2` as a Pell-Beatty membership

Let `β = 3 + 2√2` (the square of the fundamental unit `1 + √2`), `α = 3 - 2√2 = 1/β`, and
`S = {⌊k β⌋ : k ≥ 1}`, the Beatty set of `β`.

**`eleven_iff_pow_mem_S`**: the binary word `11` recurs in `√2` iff `2^n + 4 ∈ S` for
infinitely many `n`.

Proof.  Write `y m = fract (2^m √2)`, the orbit point at position `m`; `11` occurs at `m` iff
`y m ∈ [3/4, 1)`.
* `phase_eq`: `fract (-2^n α) = y (n + 1)`, since `-2^n · 3` is an integer.
* `mem_S_iff`: for `m ≥ 1`, `m ∈ S` iff some integer lies in `[m α, (m + 1) α)`.
* `pow_mem_S_iff`: `2^n + 4 ∈ S` iff `4α ≤ y (n + 1) < 5α`.  With `θ = fract (-2^n α)` the
  only integer candidate is the one at distance `θ` above `2^n α`, because `0 < 4α < 5α < 1`.
  `pow_mem_S_iff_strict` sharpens `4α ≤` to `4α <` by irrationality of `√2`.
* Interval facts: `43/64 < 4α < 91/128` and `27/32 < 5α < 1`.
* (`⇐`) `eleven_of_gt`: a phase above `43/64` has `11` at offset `0`, `2` or `4`, because
  `101010` is the largest six-bit prefix without `11`.
* (`⇒`) `escape`: from `y p ∈ [3/4, 1)` some later `y q` lies in `[3/4, 7/8)` (otherwise
  `1 - y (p + k) = 2^k (1 - y p)` stays below `1/8` for all `k`).  `hit_of_110`
  moves a phase in `[3/4, 7/8)` into `[91/128, 27/32]` after
  `0`, `1` or `3` doublings, and that interval lies in `[4α, 5α)`.

Pell numeration.  `U 0 = 0`, `U 1 = 1`, `U (j + 2) = 6 U (j + 1) - U j`, so
`U = 0, 1, 6, 35, 204, …`.  Proved here: `U_beta` (`β U j = U (j + 1) - α^j`), `floor_U_beta`
(`⌊U j β⌋ = U (j + 1) - 1` for `j ≥ 1`) and `floor_floor_beta`
(`⌊⌊k β⌋ β⌋ = 6 ⌊k β⌋ - k`).  The greedy expansion and the shift identity are in `PellGreedy`,
and the joined last-digit form
`recurrence_iff_last_zero` is in `PellLastZero`.

Numeric check (exact integers, `⌊k β⌋ = 3k + isqrt (8k²)`; not part of the build): for every
`1 ≤ m < 10^6`, `m ∈ S` iff the greedy `U`-expansion of `m + 1` has last digit (the `U 1`
digit) `0`, with `0` mismatches.  The greedy expansions of `N < 10^6` use digits `0 … 5` and
avoid `5 4* 5`, and all `235416` such strings of length `7` are greedy.  On the true digits of
`√2` for `1 ≤ n < 1900`: every `n` with `2^n + 4 ∈ S` has `11` at `n + 1`, `n + 3` or
`n + 5`, and every `110` at `q` has `2^n + 4 ∈ S` for some `n ∈ {q - 1, q, q + 2}`.  The offsets
are measured from the `110`; from an arbitrary `11`, which may sit inside a run `111…`, the set
`{p - 1, p, p + 2}` fails `119` times.

**Weight.**  This is an exact arithmetic reformulation of the lane's headline question (does
`11` recur in unscaled `√2`?) as recurrence of the Beatty membership `2^n + 4 ∈ ⌊ℕ β⌋` for
`β = 3 + 2√2`.  Via `PellLastZero` it is also, formally, a last-digit condition in the
Pell numeration `U = 1, 6, 35, 204, …`.  It decides nothing and claims no recurrence.  Its
value is a fixed-radix target with a simple admissibility language: digits `0 … 5`, no factor
`5 4* 5`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellBeatty11

open NormalNumbers NormalNumbers.SqrtTwoRoutes.TripleCountFive

/-! ## The constants -/

/-- `β = 3 + 2√2 = (1 + √2)^2`. -/
noncomputable def β : ℝ := 3 + 2 * Real.sqrt 2

/-- `α = 3 - 2√2 = 1/β`. -/
noncomputable def α : ℝ := 3 - 2 * Real.sqrt 2

/-- The Beatty set `{⌊k β⌋ : k ≥ 1}`. -/
def S : Set ℕ := {m | ∃ k : ℕ, 1 ≤ k ∧ ⌊(k : ℝ) * β⌋ = m}

/-- The orbit point `fract (2^m √2)`. -/
noncomputable def y (m : ℕ) : ℝ := Int.fract (2 ^ m * Real.sqrt 2)

theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem sqrt_two_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_two_lt : Real.sqrt 2 < 1415 / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem α_mul_β : α * β = 1 := by
  unfold α β; nlinarith [sqrt_two_sq]

theorem α_add_β : α + β = 6 := by unfold α β; ring

theorem α_pos : 0 < α := by unfold α; linarith [sqrt_two_lt]

theorem α_lt_one : α < 1 := by unfold α; linarith [sqrt_two_gt]

theorem α_sq : α ^ 2 = 6 * α - 1 := by unfold α; nlinarith [sqrt_two_sq]

theorem β_sq : β ^ 2 = 6 * β - 1 := by unfold β; nlinarith [sqrt_two_sq]

/-! ## Interval facts -/

theorem lt_four_α : (43 / 64 : ℝ) < 4 * α := by unfold α; linarith [sqrt_two_lt]

theorem four_α_lt : 4 * α < 91 / 128 := by unfold α; linarith [sqrt_two_gt]

theorem lt_five_α : (27 / 32 : ℝ) < 5 * α := by unfold α; linarith [sqrt_two_lt]

theorem five_α_lt_one : 5 * α < 1 := by unfold α; linarith [sqrt_two_gt]

/-! ## Phases -/

theorem fract_pow_mul_fract (k : ℕ) (z : ℝ) :
    Int.fract (2 ^ k * Int.fract z) = Int.fract (2 ^ k * z) := by
  have h : (2 : ℝ) ^ k * Int.fract z = 2 ^ k * z - ((2 ^ k * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_sub_intCast]

theorem y_add (m k : ℕ) : y (m + k) = Int.fract (2 ^ k * y m) := by
  unfold y
  rw [fract_pow_mul_fract, pow_add]
  ring_nf

theorem y_nonneg (m : ℕ) : 0 ≤ y m := Int.fract_nonneg _

theorem y_lt_one (m : ℕ) : y m < 1 := Int.fract_lt_one _

/-- `11` occurs at `m` iff the phase lies in `[3/4, 1)`. -/
theorem occurs11_iff (m : ℕ) :
    OccursAt 2 (Real.sqrt 2) [1, 1] m ↔ 3 / 4 ≤ y m ∧ y m < 1 := by
  have h := occursAt_iff_orbit_mem 2 le_rfl (Real.sqrt 2) [1, 1] (by decide) m
  have hv : blockNatVal 2 [1, 1] = 3 := rfl
  rw [h, hv]
  unfold orbit y
  simp only [Nat.cast_ofNat, List.length_cons, List.length_nil, Set.mem_Ico, mul_comm]
  norm_num

theorem fract_eq_sub {x : ℝ} (k : ℤ) (h0 : (k : ℝ) ≤ x) (h1 : x < k + 1) :
    Int.fract x = x - k :=
  Int.fract_eq_iff.mpr ⟨by linarith, by linarith, k, by ring⟩

/-- **Phase identity**: `fract (-2^n α) = fract (2^(n+1) √2)`. -/
theorem phase_eq (n : ℕ) :
    Int.fract (-(2 ^ n : ℝ) * (3 - 2 * Real.sqrt 2)) = Int.fract (2 ^ (n + 1) * Real.sqrt 2) := by
  have h : -(2 ^ n : ℝ) * (3 - 2 * Real.sqrt 2)
      = ((-(3 * 2 ^ n) : ℤ) : ℝ) + 2 ^ (n + 1) * Real.sqrt 2 := by
    push_cast; ring
  rw [h, Int.fract_intCast_add]

/-! ## Beatty membership -/

theorem floor_eq_iff (k : ℝ) (m : ℤ) :
    ⌊k * β⌋ = m ↔ (m : ℝ) * α ≤ k ∧ k < ((m : ℝ) + 1) * α := by
  have hab := α_mul_β
  have ha := α_pos
  have hb : 0 < β := by nlinarith
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 ha.le
    have e2 := mul_lt_mul_of_pos_right h2 ha
    have hk : k * β * α = k := by rw [mul_assoc, mul_comm β, hab, mul_one]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 hb.le
    have e2 := mul_lt_mul_of_pos_right h2 hb
    have h3 : (m : ℝ) * α * β = m := by rw [mul_assoc, hab, mul_one]
    have h4 : ((m : ℝ) + 1) * α * β = m + 1 := by rw [mul_assoc, hab, mul_one]
    exact ⟨by linarith, by linarith⟩

/-- **Beatty membership**: for `m ≥ 1`, `m ∈ S` iff `[m α, (m + 1) α)` contains an integer. -/
theorem mem_S_iff (m : ℕ) (hm : 1 ≤ m) :
    m ∈ S ↔ ∃ h : ℤ, (m : ℝ) * α ≤ h ∧ (h : ℝ) < ((m : ℝ) + 1) * α := by
  constructor
  · rintro ⟨k, -, hk⟩
    refine ⟨k, ?_⟩
    have := (floor_eq_iff (k : ℝ) (m : ℤ)).mp hk
    push_cast at this ⊢
    exact this
  · rintro ⟨h, h1, h2⟩
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < h := by nlinarith [α_pos]
    have hpos' : 0 < h := by exact_mod_cast hpos
    refine ⟨h.toNat, by omega, ?_⟩
    have hc : ((h.toNat : ℕ) : ℝ) = (h : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos'.le]
    rw [hc]
    exact_mod_cast (floor_eq_iff (h : ℝ) (m : ℤ)).mpr (by push_cast; exact ⟨h1, h2⟩)

/-- **`2^n + 4 ∈ S` as a phase window**: `4α ≤ fract (2^(n+1) √2) < 5α`. -/
theorem pow_mem_S_iff (n : ℕ) :
    (2 ^ n + 4 : ℕ) ∈ S ↔ 4 * α ≤ y (n + 1) ∧ y (n + 1) < 5 * α := by
  have hθ : Int.fract (-((2 : ℝ) ^ n * α)) = y (n + 1) := by
    rw [← neg_mul]; unfold α y; exact phase_eq n
  set A : ℝ := (2 : ℝ) ^ n * α with hA
  have hfl := Int.floor_add_fract (-A)
  rw [hθ] at hfl
  set c : ℤ := ⌊-A⌋ with hc
  have hy0 := y_nonneg (n + 1)
  have hy1 := y_lt_one (n + 1)
  have h4 := lt_four_α
  have h5 := five_α_lt_one
  rw [mem_S_iff _ (Nat.succ_le_of_lt (by positivity))]
  push_cast
  have e4 : ((2 : ℝ) ^ n + 4) * α = A + 4 * α := by rw [hA]; ring
  have e5 : ((2 : ℝ) ^ n + 4 + 1) * α = A + 5 * α := by rw [hA]; ring
  rw [e4, e5]
  constructor
  · rintro ⟨h, h1, h2⟩
    have t1 : ((h + c : ℤ) : ℝ) < 1 := by push_cast; linarith
    have t2 : (-1 : ℝ) < ((h + c : ℤ) : ℝ) := by push_cast; linarith
    have t1' : h + c < 1 := by exact_mod_cast t1
    have t2' : -1 < h + c := by exact_mod_cast t2
    have ht : ((h + c : ℤ) : ℝ) = 0 := by
      rw [show h + c = 0 by omega]; simp
    push_cast at ht
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨-c, by push_cast; linarith, by push_cast; linarith⟩

/-- The left endpoint `4α` is never attained, by irrationality of `√2`. -/
theorem y_ne_four_α (m : ℕ) : y m ≠ 4 * α := by
  intro h
  have hfl := Int.floor_add_fract (2 ^ m * Real.sqrt 2)
  set z : ℤ := ⌊(2 : ℝ) ^ m * Real.sqrt 2⌋
  have hyd : y m = Int.fract (2 ^ m * Real.sqrt 2) := rfl
  rw [← hyd, h] at hfl
  unfold α at hfl
  have hd : (0 : ℝ) < 2 ^ m + 8 := by positivity
  have hne := (irrational_iff_ne_rational _).mp irrational_sqrt_two (z + 12) (2 ^ m + 8)
  have hd' : ((2 ^ m + 8 : ℤ) : ℝ) ≠ 0 := by push_cast; exact hd.ne'
  apply hne (by positivity)
  rw [eq_div_iff hd']
  push_cast
  linarith

/-- **`pow_mem_S_iff` with both endpoints strict.** -/
theorem pow_mem_S_iff_strict (n : ℕ) :
    (2 ^ n + 4 : ℕ) ∈ S ↔ 4 * α < y (n + 1) ∧ y (n + 1) < 5 * α := by
  rw [pow_mem_S_iff]
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (y_ne_four_α _).symm, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩

/-! ## The digit side -/

/-- **Digit side**: a phase above `43/64` puts `11` at offset `0`, `2` or `4`. -/
theorem eleven_of_gt (m : ℕ) (h : 43 / 64 < y m) :
    ∃ i ∈ ([0, 2, 4] : List ℕ), OccursAt 2 (Real.sqrt 2) [1, 1] (m + i) := by
  have h1 := y_lt_one m
  by_cases ha : 3 / 4 ≤ y m
  · exact ⟨0, by simp, (occurs11_iff _).mpr ⟨ha, h1⟩⟩
  have e2 : y (m + 2) = 4 * y m - 2 := by
    rw [y_add, fract_eq_sub 2 (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  have h2 := y_lt_one (m + 2)
  by_cases hb : 3 / 4 ≤ y (m + 2)
  · exact ⟨2, by simp, (occurs11_iff _).mpr ⟨hb, h2⟩⟩
  have e4 : y (m + 2 + 2) = 4 * y (m + 2) - 2 := by
    rw [y_add, fract_eq_sub 2 (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  refine ⟨4, by simp, (occurs11_iff _).mpr ⟨?_, y_lt_one _⟩⟩
  rw [show m + 4 = m + 2 + 2 by omega, e4]
  linarith

/-- From `y p ∈ [3/4, 1)`, some later phase lies in `[3/4, 7/8)`. -/
theorem escape (p : ℕ) (hp : 3 / 4 ≤ y p) : ∃ q ≥ p, 3 / 4 ≤ y q ∧ y q < 7 / 8 := by
  by_contra! H
  have key : ∀ k, 7 / 8 ≤ y (p + k) ∧ 1 - y (p + k) = 2 ^ k * (1 - y p) := by
    intro k
    induction k with
    | zero => exact ⟨H p le_rfl hp, by simp⟩
    | succ k ih =>
      have hl := y_lt_one (p + k)
      have e : y (p + (k + 1)) = 2 * y (p + k) - 1 := by
        rw [← add_assoc, y_add, pow_one, fract_eq_sub 1 (by norm_num; linarith)
          (by norm_num; linarith)]
        norm_num
      have h78 : 7 / 8 ≤ y (p + (k + 1)) := H _ (by omega) (by rw [e]; linarith)
      refine ⟨h78, ?_⟩
      rw [e, pow_succ]
      linarith [ih.2]
  have hε : 0 < 1 - y p := by linarith [y_lt_one p]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - y p)) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hε] at hk
  have := key k
  linarith

/-- A `110` start reaches the interior target after `0`, `1` or `3` doublings. -/
theorem hit_of_110 (y : ℝ) (lo : 3/4 ≤ y) (hi : y < 7/8) :
    ∃ j ∈ ([0,1,3] : List ℕ), 91/128 ≤ Int.fract (2^j*y) ∧ Int.fract (2^j*y) ≤ 27/32 := by
  by_cases h : y ≤ 27/32
  · refine ⟨0, by decide, ?_⟩
    have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    simp only [pow_zero, one_mul, hf]
    exact ⟨by linarith, h⟩
  by_cases h' : y ≤ 219/256
  · have hf : Int.fract (8*y) = 8*y-6 := by
      apply Int.fract_eq_iff.mpr
      exact ⟨by linarith, by linarith, 6, by norm_num⟩
    refine ⟨3, by decide, ?_⟩
    norm_num [hf]
    constructor <;> linarith
  · have hf : Int.fract (2*y) = 2*y-1 := by
      apply Int.fract_eq_iff.mpr
      exact ⟨by linarith, by linarith, 1, by norm_num⟩
    refine ⟨1, by decide, ?_⟩
    rw [pow_one, hf]
    constructor <;> linarith

/-! ## The headline -/

/-- **`11` recurs in `√2` iff `2^n + 4 ∈ ⌊ℕ β⌋` for infinitely many `n`.** -/
theorem eleven_iff_pow_mem_S :
    Recurs (Real.sqrt 2) [1, 1] ↔ ∀ N, ∃ n ≥ N, (2 ^ n + 4 : ℕ) ∈ S := by
  constructor
  · intro hr N
    obtain ⟨p, hp, hocc⟩ := hr (N + 1)
    obtain ⟨q, hq, hq1, hq2⟩ := escape p ((occurs11_iff p).mp hocc).1
    obtain ⟨j, -, hj1, hj2⟩ := hit_of_110 (y q) hq1 hq2
    rw [← y_add] at hj1 hj2
    refine ⟨q + j - 1, by omega, (pow_mem_S_iff _).mpr ?_⟩
    rw [show q + j - 1 + 1 = q + j by omega]
    exact ⟨by linarith [four_α_lt], by linarith [lt_five_α]⟩
  · intro hs N
    obtain ⟨n, hn, hmem⟩ := hs N
    have hw := (pow_mem_S_iff n).mp hmem
    obtain ⟨i, -, hi⟩ := eleven_of_gt (n + 1) (by linarith [lt_four_α])
    exact ⟨n + 1 + i, by omega, hi⟩

/-! ## Pell numeration: identities (greedy expansion in `PellGreedy`) -/

/-- The Pell-type sequence `0, 1, 6, 35, 204, …` with `U (j + 2) = 6 U (j + 1) - U j`. -/
def U : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (j + 2) => 6 * U (j + 1) - U j

theorem U_add_two (j : ℕ) : U (j + 2) = 6 * U (j + 1) - U j := rfl

theorem U_le_succ (j : ℕ) : U j ≤ U (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih => rw [U_add_two]; omega

theorem U_add_two_cast (j : ℕ) : (U (j + 2) : ℝ) = 6 * U (j + 1) - U j := by
  rw [U_add_two, Nat.cast_sub (by have := U_le_succ j; omega)]
  push_cast; ring

/-- **`β U j = U (j + 1) - α^j`** (Binet in one line). -/
theorem U_beta (j : ℕ) : β * U j = U (j + 1) - α ^ j := by
  have key : ∀ j, β * U j = U (j + 1) - α ^ j ∧ β * U (j + 1) = U (j + 2) - α ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [U], ?_⟩
      rw [show U 1 = 1 from rfl, show U 2 = 6 from rfl]
      have := α_add_β
      push_cast; linarith
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show β * U (j + 2) = U (j + 3) - α ^ (j + 2)
      have r1 : (U (j + 2) : ℝ) = 6 * U (j + 1) - U j := U_add_two_cast j
      have r2 : (U (j + 3) : ℝ) = 6 * U (j + 2) - U (j + 1) := U_add_two_cast (j + 1)
      have e : α ^ (j + 2) = 6 * α ^ (j + 1) - α ^ j := by
        rw [pow_succ, pow_succ, mul_assoc, ← sq, α_sq]; ring
      linear_combination β * r1 + 6 * ih.2 - ih.1 - r2 + e
  exact (key j).1

/-- **`⌊U j β⌋ = U (j + 1) - 1`** for `j ≥ 1`. -/
theorem floor_U_beta (j : ℕ) (hj : 1 ≤ j) :
    ⌊(U j : ℝ) * β⌋ = (U (j + 1) : ℤ) - 1 := by
  have ha := α_pos
  have hpos : 0 < α ^ j := pow_pos ha j
  have hlt : α ^ j < 1 := pow_lt_one₀ ha.le α_lt_one (by omega)
  rw [Int.floor_eq_iff, mul_comm, U_beta]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- **`⌊⌊k β⌋ β⌋ = 6 ⌊k β⌋ - k`**, from `β² = 6 β - 1`. -/
theorem floor_floor_beta (k : ℕ) :
    ⌊(⌊(k : ℝ) * β⌋ : ℝ) * β⌋ = 6 * ⌊(k : ℝ) * β⌋ - k := by
  set m : ℤ := ⌊(k : ℝ) * β⌋
  set f : ℝ := (k : ℝ) * β - m with hf
  have hf0 : 0 ≤ f := by rw [hf]; linarith [Int.floor_le ((k : ℝ) * β)]
  have hf1 : f < 1 := by rw [hf]; linarith [Int.lt_floor_add_one ((k : ℝ) * β)]
  have ha := α_pos
  have ha1 := α_lt_one
  have hab := α_add_β
  have key : (m : ℝ) * β = 6 * m - k + f * α := by
    have hα : α = 6 - β := by linarith
    rw [hf, hα]
    linear_combination (k : ℝ) * β_sq
  have hfa0 : 0 ≤ f * α := mul_nonneg hf0 ha.le
  have hfa1 : f * α < 1 := by nlinarith
  rw [Int.floor_eq_iff, key]
  push_cast
  exact ⟨by linarith, by linarith⟩

end NormalNumbers.SqrtTwoRoutes.PellBeatty11
