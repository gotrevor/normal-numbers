/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicSound

/-!
# The hole-entropy wall for `11`: no `11`-forcing window has low-complexity survivors

**Route screened.**  Transcendence-from-low-complexity results (Ferenczi–Mauduit for Sturmian
expansions, Adamczewski–Bugeaud `p(n)/n → ∞`, Bugeaud–Kim) and the doubling map with a hole
certify, for an algebraic irrational `x`, that the orbit `fract (2^n x)` enters a window `H`
infinitely often *only when every orbit avoiding `H` forever is low-complexity*.  An open
semicircle is such a window, which gives prior-art visits of every open semicircle.  This file
shows that no window which forces the word `11` has this property.

* `avoid11_iff_orbit_le`: `x` has no `11` from position `m` on iff `fract (2^n x) ≤ 2/3` for
  every `n ≥ m`.  This is sharp: `2/3 = 0.1010…`.
* `goldReal c` (for `c : ℕ → Bool`) is the real with binary digit `c n` at position `2n` and `0`
  at position `2n + 1`.  `goldReal_injective` holds, and `goldReal_no11` says `11` occurs nowhere.
* **`forcing_survivors_not_countable`**: if every visit of an orbit to a window `H` produces
  `11` within `k` positions, then the reals whose whole orbit avoids `H` are uncountable.  They
  contain every `goldReal c`, an injective image of Cantor space.
  `hole_survivors_not_countable` is the same conclusion for any `H ⊆ (2/3, ∞)`.
* `elevenFree_not_countable`: the reals with no `11` anywhere are uncountable.

**Weight: a scoped refutation (calibration), not progress on the headline.**  It retires
"choose a cleverer hole or window and apply complexity transcendence" as a route to `11` in `√2`.
The entropy statements are numerical or prose (`experiments/hole_wall/survivor_entropy.py`,
exact rationals).  For holes `(a, 1)`, the survivor
count is linear at `a = 1/2`, already positive-entropy at `a = 5/9`, and exactly Fibonacci
(`log₂ φ ≈ 0.694` bits per digit) for `a ∈ [2/3, 3/4]`: any `11` reaches `≥ 3/4`, and every
`11`-free tail is `≤ 2/3`.  Above `3/4` it is strictly larger: for `3/4 + 2^(-K-2) < a` the
prefix code `{0, 10, 11 0^K}` generates survivors.  So every `11`-forcing window leaves *at
least* golden-mean entropy, not exactly that.  The hole `[7/8, 1)`, which forces `111`, leaves
tribonacci growth.  On the complexity side, the single `11`-free sequence that concatenates every
`11`-free word with a separating `0` has `F (L + 2)` factors of each length `L`.  So a
factor-complexity lower bound of the Adamczewski–Bugeaud type cannot by itself exclude
`11`-avoidance.  This file does NOT claim that every complexity-based arithmetic argument fails.
The lane's rational affine transfers (`×3` carry-free OR-code, `SevenTransfer`,
`FiveThirdTransfer`) are finite-to-one finite-state maps and should preserve entropy, so composing
them with these theorems does not obviously help.  That remark is prose, not formalized.

Does not refute: any route that uses the arithmetic of `√2` beyond its digit complexity (the
Pell/Beatty membership `PellBeatty11`, the Subspace-theorem lookahead bound), or
multi-image rigidity statements (`MultiImageRigid`) that are not of hole/complexity type.
-/

namespace NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

open NormalNumbers MultiImageRigidity TriplePin RigidRatio PeriodicSound

/-! ## `11`-avoidance is the orbit bound `≤ 2/3` -/

theorem occurs11_iff (x : ℝ) (m : ℕ) :
    OccursAt 2 x [1, 1] m ↔ 3 / 4 ≤ Int.fract (2 ^ m * x) ∧ Int.fract (2 ^ m * x) < 1 := by
  have h := occursAt_iff_orbit_mem 2 le_rfl x [1, 1] (by decide) m
  have hv : blockNatVal 2 [1, 1] = 3 := rfl
  rw [h, hv]
  unfold orbit
  simp only [Nat.cast_ofNat, List.length_cons, List.length_nil, Set.mem_Ico, mul_comm]
  norm_num

theorem fract_two_pow_mul (k : ℕ) (z : ℝ) :
    Int.fract (2 ^ k * Int.fract z) = Int.fract (2 ^ k * z) := by
  have h : (2 : ℝ) ^ k * Int.fract z = 2 ^ k * z - ((2 ^ k * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_sub_intCast]

theorem orb_add (x : ℝ) (m k : ℕ) :
    Int.fract (2 ^ (m + k) * x) = Int.fract (2 ^ k * Int.fract (2 ^ m * x)) := by
  rw [fract_two_pow_mul, pow_add]; ring_nf

/-- A phase in `(2/3, 3/4)` moves to `4 y - 2`, whose distance above `2/3` is four times larger. -/
theorem escape_two_thirds (x : ℝ) (p : ℕ) (hp : 2 / 3 < Int.fract (2 ^ p * x)) :
    ∃ q ≥ p, OccursAt 2 x [1, 1] q := by
  by_contra! H
  have key : ∀ k, 2 / 3 < Int.fract (2 ^ (p + 2 * k) * x) ∧
      Int.fract (2 ^ (p + 2 * k) * x) - 2 / 3 = 4 ^ k * (Int.fract (2 ^ p * x) - 2 / 3) := by
    intro k
    induction k with
    | zero => exact ⟨hp, by simp⟩
    | succ k ih =>
      set y := Int.fract (2 ^ (p + 2 * k) * x)
      have hy34 : y < 3 / 4 := by
        by_contra hc
        exact H (p + 2 * k) (by omega)
          ((occurs11_iff x _).mpr ⟨by linarith, Int.fract_lt_one _⟩)
      have e : Int.fract (2 ^ (p + 2 * (k + 1)) * x) = 4 * y - 2 := by
        rw [show p + 2 * (k + 1) = p + 2 * k + 2 by ring, orb_add]
        apply Int.fract_eq_iff.mpr
        exact ⟨by norm_num; linarith [ih.1], by linarith, 2, by simp only [y]; ring⟩
      rw [e, pow_succ]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hε : 0 < Int.fract (2 ^ p * x) - 2 / 3 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (Int.fract (2 ^ p * x) - 2 / 3))
    (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hε] at hk
  have h2 := (key k).2
  have h3 := Int.fract_lt_one (2 ^ (p + 2 * k) * x)
  linarith

/-- **`11`-avoidance from `m` on is exactly the orbit bound `fract (2^n x) ≤ 2/3`
from `m` on.** -/
theorem avoid11_iff_orbit_le (x : ℝ) (m : ℕ) :
    (∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) ↔ ∀ n ≥ m, Int.fract (2 ^ n * x) ≤ 2 / 3 := by
  constructor
  · intro h n hn
    by_contra hc
    obtain ⟨q, hq, hocc⟩ := escape_two_thirds x n (lt_of_not_ge hc)
    exact h q (by omega) hocc
  · intro h n hn hocc
    have := ((occurs11_iff x n).mp hocc).1
    have := h n hn
    linarith

/-! ## A Cantor space of `11`-free reals -/

/-- Block digits `10` (for `true`) or `00` (for `false`) in base `4`. -/
def gold (c : ℕ → Bool) (j : ℕ) : ℕ := if c j then 2 else 0

theorem gold_bound (c : ℕ → Bool) (j : ℕ) : gold c j + 2 ≤ 2 ^ 2 := by
  unfold gold; split_ifs <;> norm_num

/-- The real with binary digit `c n` at position `2n` and `0` at position `2n + 1`. -/
noncomputable def goldReal (c : ℕ → Bool) : ℝ := blockReal 2 (gold c)

theorem dg_gold_even (c : ℕ → Bool) (n : ℕ) :
    dg (goldReal c) (2 * n) = if c n then 1 else 0 := by
  have := dg_blockReal (B := gold c) (by norm_num) (gold_bound c) n 0 (by norm_num)
  rw [show 2 * n + 0 = 2 * n by ring] at this
  unfold goldReal; rw [this]; unfold gold; split_ifs <;> norm_num

theorem dg_gold_odd (c : ℕ → Bool) (n : ℕ) : dg (goldReal c) (2 * n + 1) = 0 := by
  have := dg_blockReal (B := gold c) (by norm_num) (gold_bound c) n 1 (by norm_num)
  unfold goldReal; rw [this]; unfold gold; split_ifs <;> norm_num

/-- **`goldReal c` has no `11` anywhere.** -/
theorem goldReal_no11 (c : ℕ → Bool) (n : ℕ) : ¬ OccursAt 2 (goldReal c) [1, 1] n := by
  intro h
  have h0 : dg (goldReal c) n = 1 := h 0 (by simp)
  have h1 : dg (goldReal c) (n + 1) = 1 := h 1 (by simp)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [dg_gold_odd] at h1; exact absurd h1 (by norm_num)
  · rw [dg_gold_odd] at h0; exact absurd h0 (by norm_num)

theorem goldReal_injective : Function.Injective goldReal := by
  intro c c' h
  funext n
  have e := dg_gold_even c n
  rw [h, dg_gold_even] at e
  cases hc : c n <;> cases hc' : c' n <;> simp_all

/-- Cantor space is uncountable (diagonal argument). -/
theorem not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hf fun n => !f n n
  have := congrFun hk k
  cases h : f k k <;> simp_all

/-- Any set containing every `goldReal c` is uncountable. -/
theorem not_countable_of_gold {A : Set ℝ} (hA : ∀ c, goldReal c ∈ A) : ¬ A.Countable := by
  intro hc
  have hr : (Set.range goldReal).Countable := hc.mono (by rintro _ ⟨c, rfl⟩; exact hA c)
  have := hr.to_subtype
  exact not_countable_cantor (Function.Injective.countable
    (f := fun c => (⟨goldReal c, c, rfl⟩ : Set.range goldReal))
    (fun a b hab => goldReal_injective (congrArg Subtype.val hab)))

/-- **The reals with no `11` anywhere are uncountable.** -/
theorem elevenFree_not_countable :
    ¬ Set.Countable {x : ℝ | ∀ n, ¬ OccursAt 2 x [1, 1] n} :=
  not_countable_of_gold fun c n => goldReal_no11 c n

/-! ## The wall -/

/-- **Hole survivors are uncountable for every window above `2/3`.**  In particular no
"every survivor is eventually Sturmian or periodic" theorem holds for a window that forces `11`. -/
theorem hole_survivors_not_countable (H : Set ℝ) (hH : ∀ y ∈ H, 2 / 3 < y) :
    ¬ Set.Countable {x : ℝ | ∀ n : ℕ, Int.fract (2 ^ n * x) ∉ H} := by
  refine not_countable_of_gold fun c n hn => ?_
  have hle := (avoid11_iff_orbit_le (goldReal c) 0).mp (fun k _ => goldReal_no11 c k) n
    (Nat.zero_le _)
  linarith [hH _ hn]

/-- **The wall, in forcing form.**  If every visit of any real's orbit to `H` produces `11`
within the next `k` positions, then the reals whose whole orbit avoids `H` are uncountable. -/
theorem forcing_survivors_not_countable (H : Set ℝ) (k : ℕ)
    (hH : ∀ x : ℝ, ∀ n : ℕ, Int.fract (2 ^ n * x) ∈ H →
      ∃ i ≤ k, OccursAt 2 x [1, 1] (n + i)) :
    ¬ Set.Countable {x : ℝ | ∀ n : ℕ, Int.fract (2 ^ n * x) ∉ H} := by
  refine not_countable_of_gold fun c n hn => ?_
  obtain ⟨i, -, hi⟩ := hH _ n hn
  exact goldReal_no11 c _ hi

end NormalNumbers.SqrtTwoRoutes.HoleEntropyWall
